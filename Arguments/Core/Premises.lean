import Lean

/-!
Commands for reading an argument.

* `#premises conclusion` lists what a conclusion rests on and what it was given but didn't use.
  It handles both ways of writing premises in this repo:
  - as an `axiom` (older files): every axiom the proof uses, from any file, and the ones declared
    beside it (same namespace) that it doesn't. Vocabulary (`axiom Liberty : Method → Prop`) is
    left out.
  - as a hypothesis (files written with readings): if the conclusion is `Follows r`, the
    definition is unfolded and each hypothesis that is a documented premise is listed, marked
    used or not used by this proof.
* `#readings Follows` lists every reading of an argument and whether the argument has been
  proved to follow, or to fail, under it.
* `#quotes "file"` checks that every quoted passage in the doc comments of the current namespace
  appears word for word in the source text, and reports which paragraphs of the source nothing
  quotes.
-/

open Lean Elab Command Meta

namespace ArgumentTools

/-- The doc comment of `n`, or of the head of its type if it has none of its own
(`axiom x : P world` borrows the one on `P`). -/
def describe (env : Environment) (n : Name) : CommandElabM String := do
  let borrowed ← match (env.find? n).bind (·.type.getAppFn.constName?) with
    | some h => findDocString? env h
    | none => pure none
  let doc := ((← findDocString? env n).or borrowed).getD "(no description)"
  let spaced := doc.map fun c => if c.isWhitespace then ' ' else c
  return " ".intercalate ((spaced.splitOn " ").filter (!·.isEmpty))

/-- Unfold definitions at the head of `e` until a `∀` (or `→`) appears. -/
partial def exposeHypotheses (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  if e.isForall then return e
  match ← unfoldDefinition? e with
  | some e' => exposeHypotheses e'
  | none => return e

/-- A hypothesis is a premise if it's a proposition headed by a documented definition that isn't
a structure field. `w.acceptable r` is a step in the argument, not a premise. -/
def premiseName? (env : Environment) (type : Expr) : MetaM (Option Name) := do
  unless ← isProp type do return none
  let some h := type.getAppFn.constName? | return none
  if env.isProjectionFn h then return none
  let some (.defnInfo _) := env.find? h | return none
  if (← findDocString? env h).isNone then return none
  return some h

/-- Constants in `e` whose type is a structure named `Reading`. -/
def readingsIn (env : Environment) (e : Expr) : List Name :=
  let consts := e.getUsedConstants.toList
  consts.filter fun c => match env.find? c with
    | some info => match info.type.getAppFn.constName? with
      | some t => t.getString! == "Reading"
      | none => false
    | none => false

end ArgumentTools

open ArgumentTools in
elab "#premises " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some info := env.find? name | throwError "unknown {name}"
  let mut usedText := ""
  let mut unusedText := ""

  -- Premises written as hypotheses.
  let hyps ← liftTermElabM do
    let type ← exposeHypotheses info.type
    let value := (info.value? (allowOpaque := true)).getD (mkConst ``True)
    forallTelescope type fun xs _ => do
      lambdaTelescope value fun ys body => do
        let mut out : Array (Name × Bool) := #[]
        for i in [0:xs.size] do
          let some p ← premiseName? env (← inferType xs[i]!) | continue
          -- The proof uses hypothesis i if the matching λ-variable appears in its body. If the
          -- proof isn't written as enough λs to tell, count it as used.
          let used := if h : i < ys.size then body.containsFVar ys[i].fvarId! else true
          out := out.push (p, used)
        return out
  for (p, used) in hyps do
    let line := s!"\n  • {p.getString!}: {← describe env p}"
    if used then usedText := usedText ++ line else unusedText := unusedText ++ line

  -- Premises written as axioms.
  let usedAxioms ← liftCoreM <| collectAxioms name
  let isPremise (ax : Name) : CommandElabM Bool := do
    let some info := env.find? ax | return false
    liftTermElabM <| Meta.isProp info.type
  let declared := env.constants.map₂.toList.filterMap fun (n, info) =>
    if info.isAxiom && n.getPrefix == name.getPrefix then some n else none
  let byName (names : Array Name) := names.qsort (fun a b => a.toString < b.toString)
  -- Lean's own logical axioms aren't premises of the argument.
  let logic := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in byName (usedAxioms.filter (!logic.contains ·)) do
    if ← isPremise ax then usedText := usedText ++ s!"\n  • {ax.getString!}: {← describe env ax}"
  for ax in byName (declared.toArray.filter (!usedAxioms.contains ·)) do
    if ← isPremise ax then unusedText := unusedText ++ s!"\n  • {ax.getString!}: {← describe env ax}"

  if usedText.isEmpty then usedText := "\n  (none: it holds by logic and definitions alone)"
  if unusedText.isEmpty then unusedText := "\n  (none)"
  let readings := readingsIn env info.type
  let header := if readings.isEmpty then "" else
    s!"\nUnder the reading: {", ".intercalate (readings.map (·.getString!))}"
  logInfo s!"{name.getString!}{header}\nRests on:{usedText}\nGiven but not used:{unusedText}"

open ArgumentTools in
elab "#readings " id:ident : command => do
  let arg ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some argInfo := env.find? arg | throwError "unknown {arg}"
  let .forallE _ readingType _ _ := argInfo.type | throwError "{arg} doesn't take a reading"
  -- Every reading declared in this file.
  let readings := env.constants.map₂.toList.filterMap fun (n, info) =>
    if info.type == readingType && !n.isInternal then some n else none
  let readings := readings.toArray.qsort (fun a b => a.toString < b.toString)
  -- Every theorem in this file of the form `arg r` or `¬ arg r`.
  let mut verdicts : Std.HashMap Name (String × Name) := {}
  for (n, info) in env.constants.map₂.toList do
    let .thmInfo _ := info | continue
    let t := info.type
    if t.isAppOfArity arg 1 then
      if let some r := t.appArg!.constName? then verdicts := verdicts.insert r ("follows", n)
    else if t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity arg 1 then
      if let some r := t.appArg!.appArg!.constName? then verdicts := verdicts.insert r ("fails", n)
  let mut out := s!"{arg.getString!}, reading by reading:"
  for r in readings do
    let verdict := match verdicts[r]? with
      | some (v, thm) => s!"{v} ({thm.getString!})"
      | none => "not settled"
    let doc := (← findDocString? env r).getD "" |>.trimAscii.toString
    let firstLine := (doc.splitOn "\n").headD ""
    out := out ++ s!"\n  • {r.getString!}: {verdict}\n      {firstLine}"
  logInfo out

namespace ArgumentTools

/-- Collapse runs of whitespace to one space, so line breaks in a doc comment don't matter. -/
def normalize (s : String) : String :=
  let spaced := s.map fun c => if c.isWhitespace then ' ' else c
  " ".intercalate ((spaced.splitOn " ").filter (!·.isEmpty))

/-- The passages between double quotes (straight or curly) in a doc comment. -/
def quotesIn (doc : String) : List String :=
  let marks := doc.map fun c => if c == '“' || c == '”' then '"' else c
  let parts := marks.splitOn "\""
  -- Odd-numbered pieces are inside quotes.
  (parts.zipIdx.filter (·.2 % 2 == 1)).map (normalize ·.1)

def containsText (hay needle : String) : Bool := (hay.splitOn needle).length > 1

end ArgumentTools

open ArgumentTools in
elab "#quotes " path:str : command => do
  let text ← (IO.FS.readFile path.getString : IO String)
  let paragraphs := ((text.splitOn "\n\n").map normalize).filter (!·.isEmpty)
  let whole := normalize text
  let env ← getEnv
  let ns ← getCurrNamespace
  let mut quotes : Array (Name × String) := #[]
  for (n, _) in env.constants.map₂.toList do
    unless ns.isPrefixOf n do continue
    let some doc ← findDocString? env n | continue
    for q in quotesIn doc do
      -- Short quotes ("large") are words, not passages.
      if (q.splitOn " ").length ≥ 3 then quotes := quotes.push (n, q)
  let mut bad := 0
  for (n, q) in quotes do
    unless containsText whole q do
      bad := bad + 1
      logError s!"{n}: not in {path.getString}: \"{q}\""
  let quoted := (paragraphs.zipIdx.filter fun (p, _) =>
    quotes.any fun (_, q) => containsText p q).map (·.2 + 1)
  let missing := (List.range paragraphs.length).map (· + 1) |>.filter (!quoted.contains ·)
  logInfo s!"{quotes.size - bad} of {quotes.size} quotes found in {path.getString}.\n\
    Paragraphs quoted: {quoted.length} of {paragraphs.length} ({quoted}).\n\
    Paragraphs nothing quotes: {missing}"

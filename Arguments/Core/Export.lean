import Arguments.Core.Check

/-! `#export_library "library.json"`: everything in the library, for people's viewers and for programs.
The form is in `docs/library-format.md`. -/

open Lean Elab Command Meta

namespace LibraryTools

def squash (s : String) : String :=
  " ".intercalate (((s.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty))

def says (n : Name) : CommandElabM String := return squash ((← findDocString? (← getEnv) n).getD "")

/-- The Lean text of a declaration, without its description, and the line it starts on. For a theorem,
only the statement. -/
def leanText (L : Library) (n : Name) : CommandElabM (String × Nat) := do
  let some r ← liftCoreM <| findDeclarationRanges? n | return ("", 0)
  let first := r.range.pos.line
  let mut ls := ((L.source[L.moduleOf n]?.getD #[]).extract (first - 1) r.range.endPos.line).toList
  let mut line := first
  if (ls.headD "").startsWith "/--" then
    while !ls.isEmpty && ((ls.headD "").splitOn "-/").length == 1 do ls := ls.drop 1; line := line + 1
    ls := ls.drop 1; line := line + 1
  let text := "\n".intercalate ls
  unless L.isA n .result do return (text, line)
  -- Stop at the first `:=` that isn't inside brackets.
  let mut depth : Int := 0
  let mut out : List Char := []
  let mut prev := ' '
  for c in text.toList do
    if "([{⟨".contains c then depth := depth + 1
    if ")]}⟩".contains c then depth := depth - 1
    if c == '=' && prev == ':' && depth == 0 then return ((String.ofList (out.drop 1).reverse).trimAscii.toString, line)
    out := c :: out
    prev := c
  return (text, line)

/-- `FACT (Brutus): people…` is a fact that says `people…`. -/
def sortPremise (s : String) : String × String :=
  match s.splitOn ": " with
  | head :: more@(_ :: _) =>
    let is (w : String) := (head.splitOn w).length > 1
    let kind := if is "VALUE" then "value" else if is "FACT" then "fact" else if is "MEANING" then "meaning" else "other"
    if kind == "other" && !is "LAW" then ("other", s) else (kind, ": ".intercalate more)
  | _ => ("other", s)

/-- The comment beside or above a hypothesis in the source, which is where older files say what kind
of premise it is. -/
def commentOn (text : String) (hyp : String) : Option String := do
  let ls := (text.splitOn "\n").map (·.trimAscii.toString)
  let k ← ls.findIdx? fun l => (l.splitOn s!"({hyp} ").length > 1
  let beside := (ls[k]?.getD "").splitOn "-- "
  if beside.length > 1 then return beside.getLast!
  let above := ((ls.take k).reverse.takeWhile (·.startsWith "--")).reverse
  guard (!above.isEmpty)
  return squash (" ".intercalate (above.map fun l => (l.dropWhile fun c => c == '-' || c == ' ').toString))

def premiseJson (id kind says : String) (used : Bool) : Json :=
  Json.mkObj [("id", id), ("kind", kind), ("says", says), ("used", used)]

/-- Unfold definitions at the head of `e` until a `∀` appears. -/
partial def expose (e : Expr) : MetaM Expr := do
  if e.headBeta.isForall then return e.headBeta
  match ← unfoldDefinition? e.headBeta with
  | some e' => expose e'
  | none => return e.headBeta

/-- What a result assumes: its hypotheses, and any axioms underneath it. -/
def premisesOf (L : Library) (n : Name) : CommandElabM (Array Json) := do
  let env ← getEnv
  let some info := env.find? n | return #[]
  let (text, _) ← leanText L n
  let mut out := #[]
  let hyps ← liftTermElabM do
    forallTelescope (← expose info.type) fun xs _ =>
      lambdaTelescope ((info.value? (allowOpaque := true)).getD (mkConst ``True)) fun ys body => do
        let mut hs : Array (Name × Option Name × String × Bool) := #[]
        for i in [0:xs.size] do
          let t ← inferType xs[i]!
          unless ← isProp t do continue
          let head := t.getAppFn.constName?.filter fun h =>
            L.home.contains h && !env.isProjectionFn h && (env.find? h).any (·.isDefinition)
          let used := if h : i < ys.size then body.containsFVar ys[i].fvarId! else true
          hs := hs.push (← xs[i]!.fvarId!.getUserName, head, (toString (← ppExpr t)).replace "✝" "", used)
        return hs
  for (x, head, shown, used) in hyps do
    let named := x.eraseMacroScopes.toString
    let doc ← match head with | some h => says h | none => pure ""
    let words := if (named.splitOn "_").length > 1 then named.replace "_" " " else shown
    let (kind, text) := match (commentOn text named).map sortPremise with
      | some (k, t) => if k == "other" then (if doc.isEmpty then ("other", words) else sortPremise doc) else (k, t)
      | none => if doc.isEmpty then ("other", words) else sortPremise doc
    out := out.push (premiseJson (match head with | some h => toString h | none => s!"{n}#{named}") kind text used)
  -- Axioms, followed down through the results it uses.
  let mut todo := [n]
  let mut seen : NameSet := {}
  let mut found : List Name := []
  while !todo.isEmpty do
    let x := todo.headD .anonymous
    todo := todo.drop 1
    if seen.contains x then continue
    seen := seen.insert x
    if (env.find? x).any (·.isAxiom) then found := x :: found
    todo := ((L.uses.find? x).getD {}).toList ++ todo
  for x in found.toArray.qsort (toString · < toString ·) do
    let some i := env.find? x | continue
    unless ← liftTermElabM (isProp i.type) do continue
    let own ← says x
    let doc ← if own.isEmpty then (match i.type.getAppFn.constName? with | some h => says h | none => pure "") else pure own
    let (kind, text) := sortPremise doc
    out := out.push (premiseJson (toString x) kind text true)
  return out

def names (ns : List Name) : Json := Json.arr ((ns.map toString).toArray.qsort (· < ·) |>.map Json.str)
def orNull (n : Option Name) : Json := n.elim Json.null fun n => Json.str (toString n)

def place (L : Library) (n : Name) : CommandElabM (List (String × Json)) := do
  let (text, line) ← leanText L n
  return [("id", toString n), ("lean", text), ("line", line),
    ("file", ((L.moduleOf n).toString.replace "." "/") ++ ".lean")]

def verdictName : Verdict → String
  | .follows => "follows" | .fails => "fails" | .splits => "splits" | .breaks => "breaks" | .undecided => "open"
def outcomeName : Outcome → String
  | .upheld => "upheld" | .rejected => "rejected" | .undecided => "undecided"
def stageName : Stage → String
  | .sketched => "sketched" | .dug => "dug" | .challenged => "challenged"
def endingJson : Ending → Json
  | .proved s => go "proved" s | .fact s => go "fact" s | .value s => go "value" s
  | .meaning s => go "meaning" s | .model s => go "model" s
where go (k s : String) := Json.mkObj [("kind", k), ("says", s)]

def libraryJson (L : Library) : CommandElabM Json := do
  let env ← getEnv
  let inArea (k : Kind) (a : Name) := (L.all k).toList.filter fun n => L.areaOf n == some a
  let areas ← L.areas.mapM fun (n, a) => do
    let knobs ← match a.worlds.bind env.find? with
      | some i => match i.type with
        | .forallE _ (.const k _) _ _ => (getStructureFields env k).mapM fun f =>
            return Json.mkObj [("name", toString f), ("says", ← says (k ++ f))]
        | _ => pure #[]
      | none => pure #[]
    let knobs := knobs ++ (← ((L.ds.filter fun (k, _, _) => knobExt.hasTag env k && L.areaOf k == some n).mapM
      fun (k, _, _) => return Json.mkObj [("name", last k), ("says", ← says k)]))
    return Json.mkObj [("id", toString n), ("title", a.title), ("question", a.question),
      ("world", orNull a.world), ("knobs", Json.arr knobs), ("phrases", names (inArea .phrase n)),
      ("cases", names (inArea .case n)), ("claims", names (inArea .claim n))]
  let phrases ← (L.all .phrase).mapM fun n => do
    let users := ((L.usedBy n).toList.filterMap fun u => (L.argumentOf u).map (·.1)).eraseDups
    let some i := env.find? n | return Json.null
    let ty := toString (← liftTermElabM (ppExpr i.type))
    -- What the definition is built from, inside the library: for finding phrases that may be one idea.
    let parts := (i.value?.map (·.getUsedConstants) |>.getD #[]).filter fun c => c != n && L.ds.any (·.1 == c)
    return Json.mkObj ((← place L n) ++ [("area", orNull (L.areaOf n)), ("says", ← says n),
      ("word", (phraseExt.getParam? env n).getD ""), ("usedBy", names users), ("madeBy", orNull (L.madeBy n)),
      ("type", ty), ("builtFrom", Json.arr (parts.toList.eraseDups.toArray.map fun c => Json.str (toString c)))])
  let cases ← (L.all .case).mapM fun n => do
    return Json.mkObj ((← place L n) ++ [("area", orNull (L.areaOf n)), ("says", ← says n),
      ("verdict", if openCaseExt.hasTag env n then "open" else "clear"), ("madeBy", orNull (L.madeBy n)),
      ("proofs", names ((L.usedBy n).toList.filter fun u => L.isA u .result))])
  let mut clashes : Array (Name × List Name) := #[]
  for (n, _, _) in L.ds do
    if clashExt.hasTag env n then
      if let .ok cs ← clashBetween L n then clashes := clashes.push (n, cs)
  let claims ← (L.all .claim).mapM fun n => do
    let mine := clashes.filter (·.2.contains n)
    let status := if claimExt.hasTag env n then "accepted" else if openQuestionExt.hasTag env n then "open" else "contested"
    return Json.mkObj ((← place L n) ++ [("area", orNull (L.areaOf n)), ("says", ← says n), ("status", status),
      ("clashesWith", names ((mine.toList.flatMap (·.2)).filter (· != n)).eraseDups),
      ("clashProofs", names (mine.toList.map (·.1))), ("madeBy", orNull (L.madeBy n))])
  let arguments ← L.arguments.mapM fun (n, a) => do
    let steps ← a.steps.toArray.mapM fun s => do
      let words ← if s.says.isEmpty then says s.by_ else pure s.says
      return Json.mkObj [("says", words), ("verdict", verdictName s.verdict), ("by", toString s.by_),
        ("premises", Json.arr (← premisesOf L s.by_))]
    let source := a.source.elim Json.null fun s => Json.mkObj [("author", s.author), ("title", s.title),
      ("date", s.date), ("url", if s.url.isEmpty then Json.null else Json.str s.url)]
    return Json.mkObj [("id", toString n), ("title", a.title), ("area", toString a.area),
      ("partOf", orNull a.partOf), ("source", source), ("question", a.question), ("says", a.says),
      ("steps", Json.arr steps), ("opponent", a.opponent), ("endings", Json.arr (a.endings.toArray.map endingJson)),
      ("stage", stageName a.stage),
      ("score", Json.mkObj [("reused", (L.reused n a).length), ("added", (L.added n a).length),
        ("corrected", (L.corrections.filter (·.2.brokenBy == n)).size)]),
      ("reuses", names (L.reused n a)), ("adds", names (L.added n a)),
      ("file", ((L.moduleOf n).toString.replace "." "/") ++ ".lean"), ("line", (← leanText L n).2)]
  let results ← (L.all .result).mapM fun n => do
    return Json.mkObj ((← place L n) ++ ([("says", Json.str (← says n)), ("argument", orNull ((L.argumentOf n).map (·.1))),
      ("uses", names (((L.uses.find? n).getD {}).toList.filter L.kind.contains)),
      ("usedBy", names (L.usedBy n).toList)] : List (String × Json)))
  let corrections := L.corrections.map fun (n, c) => Json.mkObj [("id", toString n), ("date", c.date),
    ("was", c.was), ("now", c.now), ("brokenBy", toString c.brokenBy), ("by", toString c.by_)]
  let challenges := L.challenges.map fun (n, c) => Json.mkObj [("id", toString n), ("to", toString c.to),
    ("date", c.date), ("says", c.says), ("outcome", outcomeName c.outcome), ("reply", c.reply)]
  let tables := L.tables.map fun (n, t) => Json.mkObj [("id", toString n), ("area", orNull (L.areaOf n)),
    ("phrases", Json.arr (t.rows.toArray.map fun r => Json.str (toString r.1))),
    ("cases", Json.arr (t.cases.toArray.map fun c => Json.str (toString c))),
    ("cells", Json.arr (t.rows.toArray.map fun r => Json.arr (r.2.toArray.map fun
      | some b => Json.bool b | none => Json.null)))]
  let standIns ← (← standIns L).mapM fun (st, f, w) => do
    let word : Json := match w with | some w => Json.str w | none => Json.null
    return Json.mkObj ((← place L st) ++ ([("field", Json.str (toString f)), ("says", Json.str (← says (st ++ f))),
      ("word", word)] : List (String × Json)))
  let now ← (IO.Process.output { cmd := "date", args := #["+%FT%T"] } : IO _)
  return Json.mkObj [("generated", now.stdout.trimAscii.toString), ("areas", Json.arr areas), ("phrases", Json.arr phrases),
    ("cases", Json.arr cases), ("claims", Json.arr claims), ("arguments", Json.arr arguments),
    ("results", Json.arr results), ("corrections", Json.arr corrections),
    ("challenges", Json.arr challenges), ("tables", Json.arr tables), ("standIns", Json.arr standIns)]

end LibraryTools
open LibraryTools

elab "#export_library " path:str : command => do
  let j ← libraryJson (← load)
  -- Written whole and then moved, so nobody reads half a file.
  (IO.FS.writeFile (path.getString ++ ".new") (j.pretty ++ "\n") : IO Unit)
  (IO.FS.rename (path.getString ++ ".new") path.getString : IO Unit)

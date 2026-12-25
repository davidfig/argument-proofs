import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Settings

/-! The checks on the whole library, and the file people and programs read it from.

* `#check_library` fails the build if any rule in the README is broken, naming what broke it.
* `#export_library "library.json"` writes everything out, in the form `docs/library-format.md` gives. -/

open Lean Elab Command Meta

namespace LibraryTools

/-- Read a record out of a compiled file. -/
def read (α : Type) (type n : Name) : CommandElabM α := do
  let env ← getEnv
  let opts ← getOptions
  let got : Except String α := unsafe (env.evalConstCheck α opts type n)
  match got with
  | .ok a => return a
  | .error e => throwError "can't read {n}: {e}"

inductive Kind where
  | phrase | case | claim | result
  deriving BEq

structure Library where
  ds : Array (Name × ConstantInfo × Name)
  home : NameMap Name
  kind : NameMap Kind
  uses : NameMap NameSet
  areas : Array (Name × Area)
  arguments : Array (Name × Argument)
  corrections : Array (Name × Correction)
  challenges : Array (Name × Challenge)
  tables : Array (Name × Table)
  source : Std.HashMap Name (Array String)

/-- Names Lean makes up, or that only package a record, aren't results. -/
def isResult (src : Std.HashMap Name (Array String)) (n m : Name) (i : ConstantInfo) :
    CommandElabM Bool := do
  let .thmInfo _ := i | return false
  let some r ← liftCoreM <| findDeclarationRanges? n | return false
  let lines := (src[m]?.getD #[]).extract (r.range.pos.line - 1) r.range.endPos.line
  return lines.any fun l => (l.splitOn s!"theorem {last n}").length > 1

/-- What each thing rests on directly, looking through helper definitions to the next result, phrase,
case, claim or axiom. -/
partial def rest (raw : NameMap NameSet) (stop : Name → Bool) (n : Name) :
    StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? n then return s
  modify (·.insert n {})  -- nothing here is circular, but an inductive type mentions its constructors
  let mut out : NameSet := {}
  for u in ((raw.find? n).getD {}).toList do
    if u == n then continue
    if stop u then out := out.insert u
    else if raw.contains u then
      for x in (← rest raw stop u).toList do out := out.insert x
  modify (·.insert n out)
  return out

def load : CommandElabM Library := do
  let env ← getEnv
  let ds := declarations env
  let mut source : Std.HashMap Name (Array String) := {}
  let mut home : NameMap Name := {}
  let mut kind : NameMap Kind := {}
  let mut raw : NameMap NameSet := {}
  for (n, i, m) in ds do
    unless source.contains m do
      let path := (m.toString.replace "." "/") ++ ".lean"
      source := source.insert m ((← (IO.FS.readFile path : IO String)).splitOn "\n").toArray
    home := home.insert n m
    raw := raw.insert n (uses i)
    if (phraseExt.getParam? env n).isSome then kind := kind.insert n .phrase
    else if clearCaseExt.hasTag env n || openCaseExt.hasTag env n then kind := kind.insert n .case
    else if claimExt.hasTag env n || contestedExt.hasTag env n || openQuestionExt.hasTag env n then
      kind := kind.insert n .claim
    else if ← isResult source n m i then kind := kind.insert n .result
  let stop n := kind.contains n || ((env.find? n).any (·.isAxiom) && home.contains n) || n == ``sorryAx
  let mut memo : NameMap NameSet := {}
  let mut rests : NameMap NameSet := {}
  for (n, _, _) in ds do
    let (s, memo') := (rest raw stop n).run memo
    memo := memo'
    rests := rests.insert n s
  let tagged (t : TagAttribute) := (ds.filter fun (n, _, _) => t.hasTag env n).map (·.1)
  return { ds, home, kind, uses := rests, source
           areas := ← (tagged areaExt).mapM fun n => return (n, ← read Area ``Area n)
           arguments := ← (tagged argumentExt).mapM fun n => return (n, ← read Argument ``Argument n)
           corrections := ← (tagged correctionExt).mapM fun n => return (n, ← read Correction ``Correction n)
           challenges := ← (tagged challengeExt).mapM fun n => return (n, ← read Challenge ``Challenge n)
           tables := ← (tagged tableExt).mapM fun n => return (n, ← read Table ``Table n) }

namespace Library
variable (L : Library)

def moduleOf (n : Name) : Name := (L.home.find? n).getD .anonymous
def isA (n : Name) (k : Kind) : Bool := (L.kind.find? n) == some k
def all (k : Kind) : Array Name := (L.ds.filter fun (n, _, _) => L.isA n k).map (·.1)

/-- The argument written in the file `n` is in. -/
def argumentOf (n : Name) : Option (Name × Argument) :=
  L.arguments.find? fun (a, _) => L.moduleOf a == L.moduleOf n

/-- The argument that brought it in, wherever it lives now. -/
def madeBy (n : Name) : Option Name :=
  ((L.arguments.find? fun (_, a) => a.adds.contains n).orElse fun _ => L.argumentOf n).map (·.1)

def areaOf (n : Name) : Option Name :=
  ((L.areas.find? fun (_, a) => a.folder.isPrefixOf (L.moduleOf n)).map (·.1)).orElse fun _ =>
    (L.argumentOf n).map (·.2.area)

def usedBy (n : Name) : Array Name :=
  (L.ds.filter fun (m, _, _) => m != n && L.kind.contains m && ((L.uses.find? m).getD {}).contains n).map (·.1)

/-- Shared things and other arguments' results that this argument's own results rest on. -/
def reused (a : Name) (arg : Argument) : List Name := Id.run do
  let mut out : NameSet := {}
  for (n, _, m) in L.ds do
    unless m == L.moduleOf a && L.isA n .result do continue
    for u in ((L.uses.find? n).getD {}).toList do
      if L.kind.contains u && L.moduleOf u != m && !arg.adds.contains u then out := out.insert u
  return out.toList

def added (a : Name) (arg : Argument) : List Name :=
  arg.adds ++ ((L.ds.filter fun (n, _, m) =>
    m == L.moduleOf a && L.kind.contains n && !L.isA n .result).toList.map (·.1))

end Library

/-! ## Reading claims and the proofs about them -/

/-- `∀ s, C (m₁ s) … (mⱼ s)`, where each `m` is a meaning, or an area's old `worlds`, and `s` ranges over what
it takes: all of `Settings` (or the old `Knobs`), and nothing smaller. Gives the claim and the meanings used. -/
def holdsEverywhere? (dom : NameMap Expr) (t : Expr) : Option (Name × List Name) := do
  let .forallE _ bt b _ := t.consumeMData | none
  inWorld? dom bt b
where inWorld? (dom : NameMap Expr) (bt b : Expr) : Option (Name × List Name) := do
  let b := b.consumeMData
  let .const c _ := b.getAppFn | none
  let args := b.getAppArgs
  guard (!args.isEmpty)
  let mut used := []
  for a in args do
    let .app (.const m _) (.bvar 0) := a.consumeMData | none
    guard (dom.find? m == some bt.consumeMData)
    used := used ++ [m]
  some (c, used)

/-- `(∃ s, C (m s)…) ∧ ∃ s, ¬ C (m s)…`, with the same meanings on both sides. -/
def openBothWays? (dom : NameMap Expr) (t : Expr) : Option Name := do
  let t := t.consumeMData
  guard (t.isAppOfArity ``And 2)
  let yes := t.appFn!.appArg!.consumeMData
  let no := t.appArg!.consumeMData
  guard (yes.isAppOfArity ``Exists 2 && no.isAppOfArity ``Exists 2)
  let .lam _ yt y _ := yes.appArg!.consumeMData | none
  let .lam _ nt n _ := no.appArg!.consumeMData | none
  let n := n.consumeMData
  guard (n.isAppOfArity ``Not 1)
  let a ← holdsEverywhere?.inWorld? dom yt y
  let b ← holdsEverywhere?.inWorld? dom nt n.appArg!
  guard (a == b)
  return a.1

/-- The claims a clash is between, or why it isn't one. -/
def clashBetween (L : Library) (n : Name) : CommandElabM (Except String (List Name)) := do
  let some i := (← getEnv).find? n | return .error "it's missing"
  liftTermElabM <| forallTelescope i.type fun xs body => do
    unless body.isConstOf ``False do return .error "it doesn't end in False"
    let mut out := []
    for x in xs do
      let t ← inferType x
      unless ← isProp t do continue
      match t.getAppFn.constName? with
      | some c => if L.isA c .claim then out := out ++ [c] else return .error s!"it also assumes {c}, which isn't a claim"
      | none => return .error "it also assumes something that isn't a claim"
    return .ok out

/-! ## The checks -/

/-- Names every argument gives its own meaning, by design. -/
def ownVocabulary : List String := ["World", "Reading", "Follows", "Conclusion", "Knobs", "worlds", "record"]

/-- Names defined in two files with different meanings. One word, one meaning. -/
def sameWords (L : Library) : CommandElabM (Array String) := do
  let env ← getEnv
  let mut named : Std.HashMap String (List (Name × Name)) := {}
  for (n, i, m) in L.ds do
    unless i.isDefinition || i.isInductive do continue
    if ownVocabulary.contains (last n) || argumentExt.hasTag env n then continue
    let some r ← liftCoreM <| findDeclarationRanges? n | continue
    let line := " ".intercalate ((L.source[m]?.getD #[]).extract (r.range.pos.line - 1) r.range.endPos.line).toList
    unless ["def ", "abbrev ", "structure ", "inductive "].any fun k => (line.splitOn (k ++ last n)).length > 1 do continue
    named := named.insert (last n) ((n, m) :: named.getD (last n) [])
  let mut out := #[]
  for (w, ns) in named.toList do
    if (ns.map (·.2)).eraseDups.length > 1 then
      out := out.push s!"\"{w}\" is defined in more than one file: {commas (ns.map (toString ·.1))}. Make each a phrase that says which it means."
  return out

/-- Some table has a case where one of the two holds and the other doesn't. -/
def toldApart (L : Library) (p q : Name) : Bool :=
  L.tables.any fun (_, t) =>
    match t.rows.lookup p, t.rows.lookup q with
    | some a, some b => (a.zip b).any fun (x, y) => x.isSome && y.isSome && x != y
    | _, _ => false

/-- The second half of every `(name, answers)` pair written in a table's definition, in order: one per row. -/
partial def rowsWritten (e : Expr) : Array Expr :=
  let here := if e.isAppOfArity ``Prod.mk 4 && (e.getArg! 0).isConstOf ``Lean.Name then #[e.getArg! 3] else #[]
  match e with
  | .app f a => if here.isEmpty then rowsWritten f ++ rowsWritten a else here
  | .lam _ t b _ | .forallE _ t b _ => rowsWritten t ++ rowsWritten b
  | .letE _ t v b _ => rowsWritten t ++ rowsWritten v ++ rowsWritten b
  | .mdata _ b | .proj _ _ b => rowsWritten b
  | _ => here

/-- Which rows of a table were worked out from their own phrase: the row's answers mention the phrase,
by computing it, by proofs about it, or through a theorem that says they match it (`matching`). -/
def rowsFromPhrase (n : Name) (t : Table) : CommandElabM (Option (List Bool)) := do
  let some i := (← getEnv).find? n | return none
  let some v := i.value? | return none
  let v ← liftTermElabM <| Meta.zetaReduce v
  let written := rowsWritten v
  unless written.size == t.rows.length do return none
  return (t.rows.zip written.toList).map fun ((p, _), e) => e.getUsedConstants.contains p

def problems (L : Library) : CommandElabM (Array String) := do
  let env ← getEnv
  let mut bad := ← sameWords L
  let thms := L.ds.filterMap fun (n, i, _) => if L.isA n .result then some (n, i) else none
  let isArgument n := L.arguments.any (·.1 == n)
  -- Nothing rests on an unfinished proof.
  for (n, _, _) in L.ds do
    if ((L.uses.find? n).getD {}).contains ``sorryAx then bad := bad.push s!"{n} rests on an unfinished proof."
  -- Claims: accepted ones hold in every world, contested ones have a clash, open ones go both ways.
  let mut everywhere : NameSet := {}
  let mut bothWays : NameSet := {}
  -- Each meaning answers one thing in dispute, for every way of settling the open questions. Two answers to
  -- the same thing would let each claim pick whichever suits it.
  let mut dom : NameMap Expr := {}
  let mut answers : NameMap Name := {}
  let mut meanings : Array Name := #[]
  for (n, _, _) in L.ds do if meaningExt.hasTag env n then meanings := meanings.push n
  for (an, a) in L.areas do
    for part in [a.world, a.worlds] do
      if let some w := part then
        unless env.contains w do bad := bad.push s!"{an} names {w}, which doesn't exist."
    if let some w := a.worlds then meanings := meanings.push w
  for m in meanings do
    let some i := env.find? m | continue
    let .forallE _ d r _ := i.type.consumeMData
      | bad := bad.push s!"{m} is a meaning, but it doesn't take a Settings."; continue
    let d := d.consumeMData
    let ok := d.isConstOf ``Settings || (meaningExt.hasTag env m == false && d.isConst)
    let .const t _ := r.consumeMData.getAppFn
      | bad := bad.push s!"{m} is a meaning, but what it gives isn't a structure in dispute."; continue
    unless ok && !r.hasLooseBVars do
      bad := bad.push s!"{m} is a meaning, but it has to take all of Settings and nothing else."; continue
    if let some other := answers.find? t then
      bad := bad.push s!"{m} and {other} both answer {t}. Each thing in dispute gets one meaning."
    answers := answers.insert t m
    dom := dom.insert m d
  for (_, i) in thms do
    if let some (c, _) := holdsEverywhere? dom i.type then everywhere := everywhere.insert c
    if let some c := openBothWays? dom i.type then bothWays := bothWays.insert c
  -- Each open question is named after itself, so two can't be confused, and the library's answers read the
  -- settings only through them, so every question they depend on is listed.
  for (n, _, _) in L.ds do
    if knobExt.hasTag env n then
      try
        let k ← read Knob ``Knob n
        unless k.name == n do bad := bad.push s!"{n} is an open question named {k.name}. Write ⟨decl_name%⟩."
      catch _ => bad := bad.push s!"{n} is tagged as an open question, but it isn't a Knob."
  let hidden := [``Knob.mk, ``Lean.Name.str, ``Lean.Name.num, ``Lean.Name.mkStr, ``Lean.Name.mkNum,
    ``Lean.Name.mkStr1, ``Lean.Name.mkStr2, ``Lean.Name.mkStr3, ``Lean.Name.mkStr4, ``Lean.Name.mkStr5]
  for (n, i, _) in L.ds do
    if knobExt.hasTag env n then continue
    unless i.type.getUsedConstants.contains ``Settings do continue
    if let some v := i.value? then
      if v.getUsedConstants.any hidden.contains then
        bad := bad.push s!"{n} reads an open question by name. Declare it with @[knob] and use that."
  let mut clashes : List (Name × List Name) := []
  for (n, _, _) in L.ds do
    unless clashExt.hasTag env n do continue
    match ← clashBetween L n with
    | .ok cs => clashes := (n, cs) :: clashes
    | .error e => bad := bad.push s!"{n} is tagged as a clash, but {e}."
  for c in L.all .claim do
    if claimExt.hasTag env c then
      unless everywhere.contains c do
        let against := (clashes.filter (·.2.contains c)).map fun (n, cs) => s!"{commas ((cs.filter (· != c)).map toString)} ({n})"
        bad := bad.push s!"{c} is accepted, but nothing shows it holds however the open questions are settled.{if against.isEmpty then "" else s!" It clashes with {commas against}."}"
      if contestedExt.hasTag env c || openQuestionExt.hasTag env c then bad := bad.push s!"{c} can't be accepted and contested or open too."
    if contestedExt.hasTag env c then
      unless clashes.any fun (_, cs) => cs.contains c && cs.any (claimExt.hasTag env ·) do
        bad := bad.push s!"{c} is contested, but nothing proves it clashes with an accepted claim."
    if openQuestionExt.hasTag env c then
      unless bothWays.contains c do
        bad := bad.push s!"{c} is an open question, but it isn't shown answerable both ways. Either something has settled it, or the proof is missing."
  -- Cases: every one is put to a claim, in areas that have a world.
  for n in L.all .case do
    let some an := L.areaOf n | bad := bad.push s!"{n} isn't in any area."; continue
    if (L.areas.any fun (x, a) => x == an && a.world.isSome) ||
        L.ds.any (fun (m, _, _) => meaningExt.hasTag env m && L.areaOf m == some an) then
      let need := if openCaseExt.hasTag env n then openQuestionExt else claimExt
      let word := if openCaseExt.hasTag env n then "open question" else "accepted claim"
      unless (L.usedBy n).any (need.hasTag env ·) do bad := bad.push s!"No {word} says anything about the case {n}."
  -- Records.
  for (_, _, m) in L.ds do
    if (`Arguments.Areas).isPrefixOf m || m == `Arguments.Corrections || m == `Arguments.Challenges then continue
    let here := L.arguments.filter fun (a, _) => L.moduleOf a == m
    if here.size != 1 then
      let e := s!"{file m} has {here.size} records of its argument. It needs one."
      unless bad.contains e do bad := bad.push e
  for (n, a) in L.arguments do
    unless L.areas.any (·.1 == a.area) do bad := bad.push s!"{n} is in {a.area}, which isn't an area."
    if let some p := a.partOf then
      unless isArgument p && p != n do bad := bad.push s!"{n} is part of {p}, which isn't an argument."
    for s in a.steps do
      unless L.isA s.by_ .result do bad := bad.push s!"{n} has a step by {s.by_}, which isn't a result."
      if s.verdict matches .breaks then
        unless L.corrections.any fun (_, c) => c.brokenBy == n && c.by_ == s.by_ do
          bad := bad.push s!"{n} says {s.by_} broke something, but Corrections.lean doesn't say what."
    for x in a.adds do
      unless L.kind.contains x do bad := bad.push s!"{n} adds {x}, which isn't a phrase, case or claim."
    if a.stage != .sketched then
      if a.steps.isEmpty || a.opponent.isEmpty || a.endings.isEmpty then
        bad := bad.push s!"{n} says it's been dug into, but it's missing its steps, its opponent's reply or where it ended."
    if a.stage == .challenged && !L.challenges.any (fun (_, c) => c.to == n || L.madeBy c.to == some n) then
      bad := bad.push s!"{n} says it's been challenged, but there's no challenge to it."
  for (n, c) in L.corrections do
    unless L.arguments.any fun (a, r) => a == c.brokenBy && r.steps.any fun s => s.verdict matches .breaks && s.by_ == c.by_ do
      bad := bad.push s!"{n}: {c.brokenBy} has no step where {c.by_} breaks something."
  for (n, c) in L.challenges do
    unless isArgument c.to || L.kind.contains c.to do bad := bad.push s!"{n} challenges {c.to}, which isn't in the library."
    if c.outcome != .undecided && c.reply.isEmpty then bad := bad.push s!"{n} was decided without a reply."
  for (n, t) in L.tables do
    for x in t.cases do unless L.isA x .case do bad := bad.push s!"{n} has {x}, which isn't a case."
    for (p, cells) in t.rows do
      unless L.isA p .phrase do bad := bad.push s!"{n} has {p}, which isn't a phrase."
      unless cells.length == t.cases.length do bad := bad.push s!"{n} has {cells.length} answers for {p} and {t.cases.length} cases."
    -- An answer typed in by hand could say anything, and the rule below would believe it.
    match ← rowsFromPhrase n t with
    | none => bad := bad.push s!"Can't read the rows of {n}. Write them as a list of (``Phrase, answers) pairs."
    | some ok =>
      for ((p, _), fine) in t.rows.zip ok do
        unless fine do
          bad := bad.push s!"{n}'s answers for {p} aren't worked out from {p}. Compute them from it (`decide ({last p} case)`), prove them (`holds`, `fails`), or use `matching` with a theorem that they match it."
  -- Two phrases behind one word, about the same kind of thing, have to be told apart by a case: otherwise
  -- nobody can say which an argument means, and they may be one idea under two names.
  let mut byWord : Std.HashMap String (Array Name) := {}
  for p in (L.all .phrase).toList do
    if let some w := phraseExt.getParam? env p then byWord := byWord.insert w ((byWord.getD w #[]).push p)
  for (w, ps) in byWord.toList do
    let ps := ps.qsort (·.toString < ·.toString)
    for i in [0:ps.size] do
      for j in [i+1:ps.size] do
        let (p, q) := (ps[i]!, ps[j]!)
        let (some ip, some iq) := (env.find? p, env.find? q) | continue
        unless ip.type == iq.type do continue
        if ip.value? == iq.value? then continue  -- reported below, whatever the word
        unless toldApart L p q do
          bad := bad.push s!"{p} and {q} both stand behind \"{w}\", and no case tells them apart. Add a case to a table where one holds and the other doesn't, or keep one if they're the same idea. `scripts/library word \"{w}\"` shows what's there."
  -- The same definition under two names is one idea, whatever words they stand behind.
  let ps := (L.all .phrase).toList.toArray.qsort (·.toString < ·.toString)
  for i in [0:ps.size] do
    for j in [i+1:ps.size] do
      let (some ip, some iq) := (env.find? ps[i]!, env.find? ps[j]!) | continue
      if ip.type == iq.type && ip.value?.isSome && ip.value? == iq.value? then
        bad := bad.push s!"{ps[i]!} and {ps[j]!} are defined the same way, so they're one idea. Keep one."
  return bad

/-- Phrases behind one word whose types differ, so the rule above can't compare them, and that no table
tells apart either. They may still be one idea in different clothes: a dummy argument is enough to change
a type. -/
def untestedPairs (L : Library) : CommandElabM (List String) := do
  let env ← getEnv
  let mut byWord : Std.HashMap String (Array Name) := {}
  for p in (L.all .phrase).toList do
    if let some w := phraseExt.getParam? env p then byWord := byWord.insert w ((byWord.getD w #[]).push p)
  let mut out := []
  for (w, ps) in byWord.toList do
    let ps := ps.qsort (·.toString < ·.toString)
    for i in [0:ps.size] do
      for j in [i+1:ps.size] do
        let (p, q) := (ps[i]!, ps[j]!)
        let (some ip, some iq) := (env.find? p, env.find? q) | continue
        if ip.type == iq.type || toldApart L p q then continue
        out := out ++ [s!"{last p} and {last q} (\"{w}\")"]
  return out

/-- Other spellings of words the phrases stand behind. -/
def otherSpellings : List (String × String) := [("liberty", "free"), ("popular", "democracy")]

/-- Stand-ins: yes-or-no properties that a structure takes as given instead of defining. Each one is a word
the library hasn't pinned down. The structures that say what's in dispute (the ones a `@[meaning]` answers)
are left out: their one field is defined by the meaning. Gives the structure, the field, and the phrase word
it matches, if any. -/
def standIns (L : Library) : CommandElabM (Array (Name × Name × Option String)) := do
  let env ← getEnv
  let words := ((L.all .phrase).toList.filterMap fun p => phraseExt.getParam? env p).eraseDups
  let flat (s : String) : String := String.ofList (s.toLower.toList.filter Char.isAlpha)
  let mut disputed : NameSet := {}
  for (n, i, _) in L.ds do
    if meaningExt.hasTag env n then
      let head ← liftTermElabM <| forallTelescopeReducing i.type fun _ t => return t.getAppFn.constName?
      if let some h := head then disputed := disputed.insert h
  let mut out := #[]
  for (n, _, _) in L.ds do
    unless isStructure env n do continue
    if disputed.contains n then continue
    for f in getStructureFields env n do
      let some proj := env.find? (n ++ f) | continue
      let isProp ← liftTermElabM <| forallTelescopeReducing proj.type fun _ t => return t.isProp
      unless isProp do continue
      let name := (otherSpellings.lookup (flat (last f))).getD (flat (last f))
      out := out.push (n, f, words.find? fun w => flat w == name)
  return out

/-- Phrases that give the same answer in every case. -/
def twins (L : Library) : List String := Id.run do
  let mut out := []
  for (_, t) in L.tables do
    for ((p, a), k) in t.rows.zipIdx do
      for (q, b) in t.rows.drop (k + 1) do
        if a == b then out := out ++ [s!"{last p} and {last q}"]
  return out

end LibraryTools
open LibraryTools

elab "#check_library" : command => do
  let L ← load
  let bad ← problems L
  for b in bad do logError b
  let env ← getEnv
  let n (t : TagAttribute) := (L.ds.filter fun (x, _, _) => t.hasTag env x).size
  let waiting := L.challenges.filter (·.2.outcome == .undecided)
  let unused := (L.all .phrase).toList.filter fun p => (L.usedBy p).isEmpty
  let mut out := s!"{L.arguments.size} arguments, {(L.all .result).size} results, {(L.all .phrase).size} phrases, {(L.all .case).size} cases.\n"
  out := out ++ s!"{n claimExt} claims hold together however {n openQuestionExt} open questions are settled. {n contestedExt} turned away. {L.corrections.size} corrections."
  unless waiting.isEmpty do
    out := out ++ "\nWaiting for a person:"
    for (x, c) in waiting do out := out ++ s!"\n  • {x}, to {c.to}: {c.says}"
  unless (twins L).isEmpty do out := out ++ s!"\nThe same in every case, so perhaps one idea: {commas (twins L)}."
  unless unused.isEmpty do out := out ++ s!"\nPhrases nothing uses yet: {commas (unused.map last)}."
  let untested ← untestedPairs L
  unless untested.isEmpty do
    out := out ++ s!"\nBehind one word with different types, so nothing tells them apart: {commas untested}."
  let stand ← standIns L
  let named := stand.filterMap fun (st, f, w) => w.map fun w => s!"{last f} in {st} (\"{w}\" has phrases)"
  unless named.isEmpty do
    out := out ++ s!"\nTo do, words taken as given that the library already defines: {commas named.toList}."
  out := out ++ s!"\n{stand.size - named.size} other yes-or-no properties are taken as given, not defined. `scripts/library standins` lists them."
  logInfo out

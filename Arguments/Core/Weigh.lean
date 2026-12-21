import Arguments.Core.Premises

/-!
Weighing an argument: how well its conclusion is supported, given how firmly each premise is held.

The rule is the weakest link (possibilistic logic, Dubois and Prade):
* a chain of premises is as strong as its weakest premise;
* separate routes to the same conclusion, each enough alone, give it the strength of the
  strongest route.

Strength is a level, not a percentage: doubtful, toss-up, likely, very likely, certain. Only the
order matters, so nobody has to claim to know that a premise is 73% likely.

`#weigh route with [Premise := likely, Other := tossUp .. veryLikely]` weighs one argument.
`#weigh route₁, route₂, route₃ with [...]` weighs separate routes to the same conclusion. A range
`low .. high` is for premises people disagree about; the report gives the conclusion at both ends.

For each route it adds a theorem `route_weighed` that the kernel checks: for every support
measure over worlds that gives the premises at least their (low) levels, the conclusion gets at
least the route's weakest level. The report also says which premises cap the conclusion, which
ones would sink it if doubted, what would have to change to raise it, and warns when a route is a
long chain.

The weakest link ignores how doubts add up: ten "very likely" premises give "very likely", though
together they may be shakier. That's why long chains get a warning. `Weigh.Sum` at the bottom has
the opposite rule, which adds doubts up as percentages (Suppes 1966; Adams). It's the right worst
case, but on any chain of more than a few premises it guarantees almost nothing, which made it
useless as the main answer.
-/

namespace Weigh

/-- How firmly something is supported. Only the order matters. -/
inductive Strength where
  | doubtful | tossUp | likely | veryLikely | certain
  deriving DecidableEq, Repr, Inhabited

namespace Strength

def rank : Strength → Nat
  | doubtful => 0 | tossUp => 1 | likely => 2 | veryLikely => 3 | certain => 4

def ofRank : Nat → Strength
  | 0 => doubtful | 1 => tossUp | 2 => likely | 3 => veryLikely | _ => certain

instance : LE Strength := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Strength) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- The weaker of two levels. -/
def meet (a b : Strength) : Strength := if a.rank ≤ b.rank then a else b

theorem rank_meet (a b : Strength) : (meet a b).rank = min a.rank b.rank := by
  unfold meet; split <;> omega

def words : Strength → String
  | doubtful => "doubtful" | tossUp => "toss-up" | likely => "likely"
  | veryLikely => "very likely" | certain => "certain"

end Strength

/-- How firmly each claim about the world is supported. A claim is as firm as anything that
implies it, and two claims together are as firm as the weaker of them. These are the rules of a
necessity measure in possibilistic logic. -/
structure Support (Ω : Type) where
  n : (Ω → Prop) → Strength
  top : n (fun _ => True) = .certain
  mono : ∀ A B : Ω → Prop, (∀ ω, A ω → B ω) → n A ≤ n B
  meet : ∀ A B : Ω → Prop, Strength.meet (n A) (n B) ≤ n (fun ω => A ω ∧ B ω)

variable {Ω : Type}

/-- Every premise in the list holds at `ω`. -/
def AllHold : List ((Ω → Prop) × Strength) → Ω → Prop
  | [], _ => True
  | (E, _) :: rest, ω => E ω ∧ AllHold rest ω

/-- Each premise has at least its level. -/
def Meets (ν : Support Ω) : List ((Ω → Prop) × Strength) → Prop
  | [] => True
  | (E, l) :: rest => l ≤ ν.n E ∧ Meets ν rest

/-- The weakest level in the list. -/
def weakest : List ((Ω → Prop) × Strength) → Strength
  | [] => .certain
  | (_, l) :: rest => Strength.meet l (weakest rest)

theorem weakest_of_premises (ν : Support Ω) :
    ∀ L, Meets ν L → weakest L ≤ ν.n (fun ω => AllHold L ω)
  | [], _ => by
    show Strength.rank .certain ≤ (ν.n fun _ => True).rank
    rw [ν.top]; exact Nat.le_refl _
  | (E, l) :: rest, ⟨hl, hrest⟩ => by
    have ih : (weakest rest).rank ≤ (ν.n fun ω => AllHold rest ω).rank :=
      weakest_of_premises ν rest hrest
    have hl : l.rank ≤ (ν.n E).rank := hl
    have hm : (Strength.meet (ν.n E) (ν.n fun ω => AllHold rest ω)).rank ≤
        (ν.n fun ω => E ω ∧ AllHold rest ω).rank := ν.meet _ _
    show (Strength.meet l (weakest rest)).rank ≤ (ν.n fun ω => E ω ∧ AllHold rest ω).rank
    rw [Strength.rank_meet] at hm ⊢
    omega

/-- The rule. If the premises entail the conclusion in every world, the conclusion is supported
at least as firmly as the weakest premise. -/
theorem bound (ν : Support Ω) (L : List ((Ω → Prop) × Strength)) (C : Ω → Prop)
    (entail : ∀ ω, AllHold L ω → C ω) (h : Meets ν L) : weakest L ≤ ν.n C := by
  have hw : (weakest L).rank ≤ (ν.n fun ω => AllHold L ω).rank := weakest_of_premises ν L h
  have hm : (ν.n fun ω => AllHold L ω).rank ≤ (ν.n C).rank := ν.mono _ _ entail
  exact Nat.le_trans hw hm

open Classical in
/-- The rules have a model, so the theorems `#weigh` adds aren't empty: one world, where
whatever holds is certain and whatever doesn't is doubtful. -/
noncomputable def oneWorld : Support Unit where
  n A := if A () then .certain else .doubtful
  top := by simp
  mono A B h := by
    show (if A () then Strength.certain else .doubtful).rank ≤
      (if B () then Strength.certain else .doubtful).rank
    by_cases a : A ()
    · simp only [a, h () a, if_true]; exact Nat.le_refl _
    · simp only [a, if_false]; split <;> decide
  meet A B := by
    by_cases a : A () <;> by_cases b : B () <;>
      simp only [a, b, and_self, and_false, false_and, ite_true, ite_false] <;> decide

/-! ## The other rule: adding doubts up

Kept for comparison, and as the reason for the long-chain warning. If a conclusion follows from
some premises, its doubt is at most the sum of their doubts (Suppes 1966; Adams). It needs no
assumption that the premises are independent, so it's a worst case: ten premises at 90% guarantee
nothing at all. -/

namespace Sum

/-- A probability over outcomes `Ω`, in whole units out of `total`. Any probability with
rational values can be written this way, by taking `total` to be a common denominator. -/
structure Credence (Ω : Type) where
  total : Nat
  p : (Ω → Prop) → Nat
  empty : p (fun _ => False) = 0
  mono : ∀ A B : Ω → Prop, (∀ ω, A ω → B ω) → p A ≤ p B
  compl : ∀ A : Ω → Prop, p A + p (fun ω => ¬ A ω) = total
  union : ∀ A B : Ω → Prop, p (fun ω => A ω ∨ B ω) ≤ p A + p B

/-- Every premise in the list holds at `ω`. -/
def AllHold : List ((Ω → Prop) × Nat) → Ω → Prop
  | [], _ => True
  | (E, _) :: rest, ω => E ω ∧ AllHold rest ω

/-- Each premise has at least its credence, in percent. -/
def Meets (μ : Credence Ω) : List ((Ω → Prop) × Nat) → Prop
  | [] => True
  | (E, c) :: rest => c * μ.total ≤ 100 * μ.p E ∧ Meets μ rest

/-- The sum of the doubts, in percentage points. -/
def doubt : List ((Ω → Prop) × Nat) → Nat
  | [] => 0
  | (_, c) :: rest => (100 - c) + doubt rest

theorem doubt_of_premises (μ : Credence Ω) :
    ∀ L, Meets μ L → 100 * μ.p (fun ω => ¬ AllHold L ω) ≤ doubt L * μ.total
  | [], _ => by
    have : μ.p (fun ω => ¬ AllHold [] ω) ≤ μ.p (fun _ => False) :=
      μ.mono _ _ (fun _ h => h trivial)
    rw [μ.empty] at this
    simp [doubt]; omega
  | (E, c) :: rest, ⟨hc, hrest⟩ => by
    have ih := doubt_of_premises μ rest hrest
    have split : μ.p (fun ω => ¬ AllHold ((E, c) :: rest) ω) ≤
        μ.p (fun ω => (¬ E ω) ∨ ¬ AllHold rest ω) :=
      μ.mono _ _ (fun ω h => by
        by_cases he : E ω
        · exact Or.inr (fun hr => h ⟨he, hr⟩)
        · exact Or.inl he)
    have un := μ.union (fun ω => ¬ E ω) (fun ω => ¬ AllHold rest ω)
    have ce := μ.compl E
    have : 100 * μ.p (fun ω => ¬ E ω) ≤ (100 - c) * μ.total := by
      rw [Nat.sub_mul]
      have : 100 * μ.p (fun ω => ¬ E ω) + 100 * μ.p E = 100 * μ.total := by
        rw [← Nat.mul_add, Nat.add_comm, ce]
      omega
    simp only [doubt, Nat.add_mul]
    omega

/-- If the premises entail the conclusion in every outcome, the conclusion's probability is at
least 100% minus the premises' doubts. -/
theorem bound (μ : Credence Ω) (L : List ((Ω → Prop) × Nat)) (C : Ω → Prop)
    (entail : ∀ ω, AllHold L ω → C ω) (h : Meets μ L) :
    100 * μ.total ≤ 100 * μ.p C + doubt L * μ.total := by
  have hd := doubt_of_premises μ L h
  have hm : μ.p (fun ω => ¬ C ω) ≤ μ.p (fun ω => ¬ AllHold L ω) :=
    μ.mono _ _ (fun ω hc ha => hc (entail ω ha))
  have hc := μ.compl C
  have : 100 * μ.p C + 100 * μ.p (fun ω => ¬ C ω) = 100 * μ.total := by
    rw [← Nat.mul_add, hc]
  omega

end Sum

end Weigh

open Lean Elab Command Meta ArgumentTools

namespace Weigh

def Strength.ofName? : Name → Option Strength
  | `doubtful => some .doubtful
  | `tossUp => some .tossUp
  | `likely => some .likely
  | `veryLikely => some .veryLikely
  | `certain => some .certain
  | _ => none

def Strength.expr : Strength → Expr
  | .doubtful => mkConst ``Strength.doubtful
  | .tossUp => mkConst ``Strength.tossUp
  | .likely => mkConst ``Strength.likely
  | .veryLikely => mkConst ``Strength.veryLikely
  | .certain => mkConst ``Strength.certain

/-- The last part of a name: how premises and routes are shown and looked up. -/
def short (n : Name) : Name := Name.mkSimple n.componentsRev.head!.toString

/-- One route, weighed. -/
structure Route where
  name : Name
  /-- The premises it uses (full names). -/
  used : Array Name
  /-- Hypotheses it takes but doesn't use. -/
  unused : Array Name
  /-- The conclusion, with the world abstracted, to check that routes agree. -/
  goal : Expr
  checked : Name
  deriving Inhabited

/-- The route's level when each premise has the level `lv` gives it. -/
def Route.level (r : Route) (lv : Name → Nat) : Nat :=
  r.used.foldl (fun m p => min m (lv p)) 4

/-- Weigh one route: read which premises its proof uses, and add the checked theorem. -/
def weighRoute (name : Name) (levelOf : Name → Option (Strength × Strength)) : CommandElabM Route := do
  let env ← getEnv
  let some info := env.find? name | throwError "unknown {name}"
  let some value := info.value? (allowOpaque := true) | throwError "{name} has no proof to read"
  let (stmt, proof, used, unused, goal) ← liftTermElabM do
    let type ← exposeHypotheses info.type
    forallTelescope type fun xs target => do
      unless xs.size ≥ 1 do throwError "#weigh needs `∀ world, premises → conclusion`"
      let w := xs[0]!
      let worldType ← inferType w
      let mut premises : Array (Nat × Name × Expr) := #[]
      for i in [1:xs.size] do
        let t ← inferType xs[i]!
        let some p ← premiseName? env t
          | throwError "hypothesis {i} of {name} isn't a documented premise"
        premises := premises.push (i, p, t)
      let goal := (← instantiateMVars target).abstract #[w]
      lambdaTelescope value fun ys body => do
        unless ys.size ≥ xs.size do throwError "can't tell which premises {name} uses"
        let isUsed := fun ((i, _, _) : Nat × Name × Expr) => body.containsFVar ys[i]!.fvarId!
        let mut rows : Array (Name × Strength × Expr × Nat) := #[]
        for (i, p, t) in premises.filter isUsed do
          let some (lo, _) := levelOf (short p)
            | throwError "{name} uses {short p}: give it a level"
          rows := rows.push (p, lo, t, i)
        let unused := (premises.filter (! isUsed ·)).map (·.2.1)
        withLocalDeclD `Ω (mkSort Level.one) fun Ω => do
        withLocalDeclD `ν (mkApp (mkConst ``Support) Ω) fun ν => do
        withLocalDeclD `W (← mkArrow Ω worldType) fun W => do
          let eventTy ← mkArrow Ω (mkSort Level.zero)
          let levelTy := mkConst ``Weigh.Strength
          let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) eventTy levelTy
          let event (t : Expr) : MetaM Expr :=
            withLocalDeclD `ω Ω fun ω => mkLambdaFVars #[ω] (t.replaceFVar w (mkApp W ω))
          let events ← rows.mapM fun (_, _, t, _) => event t
          -- The list of (event, level) pairs, and each of its tails.
          let mut backwards : Array Expr := #[mkApp (mkConst ``List.nil [Level.zero]) pairTy]
          for k in [0:rows.size] do
            let j := rows.size - 1 - k
            let pair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) eventTy levelTy
              events[j]! rows[j]!.2.1.expr
            backwards := backwards.push
              (mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pair backwards.back!)
          let tails := backwards.reverse  -- tails[j] starts at premise j; tails[rows.size] is []
          let L := tails[0]!
          let C ← event target
          -- The entailment, from the existing proof.
          let entail ← withLocalDeclD `ω Ω fun ω => do
            let allHold := fun (l : Expr) => mkApp3 (mkConst ``Weigh.AllHold) Ω l ω
            withLocalDeclD `h (allHold L) fun h => do
              let mut vals : Array Expr := Array.replicate xs.size (mkConst ``True.intro)
              vals := vals.set! 0 (mkApp W ω)
              let mut cur := h
              for j in [0:rows.size] do
                let a := rows[j]!.2.2.1.replaceFVar w (mkApp W ω)
                let b := allHold tails[j+1]!
                vals := vals.set! rows[j]!.2.2.2 (mkApp3 (mkConst ``And.left) a b cur)
                cur := mkApp3 (mkConst ``And.right) a b cur
              let inner ← mkLambdaFVars (ys.extract xs.size ys.size) body
              let inner := inner.replaceFVars (ys.extract 0 xs.size) vals
              mkLambdaFVars #[ω, h] inner
          let support := fun (e : Expr) => mkApp3 (mkConst ``Weigh.Support.n) Ω ν e
          let hypTypes ← (rows.zip events).mapM fun ((_, lo, _, _), e) =>
            mkAppM ``LE.le #[lo.expr, support e]
          let weakestLevel := rows.foldl (fun m (_, lo, _, _) => Strength.meet m lo) .certain
          let concl ← mkAppM ``LE.le #[weakestLevel.expr, support C]
          let decls := (rows.zip hypTypes).map fun ((p, _), t) => (short p, fun _ => pure t)
          withLocalDeclsD decls fun hs => do
            -- `Meets ν L`, built from the separate hypotheses.
            let mut meets := mkConst ``True.intro
            for k in [0:rows.size] do
              let j := rows.size - 1 - k
              let b := mkApp3 (mkConst ``Weigh.Meets) Ω ν tails[j+1]!
              meets := mkApp4 (mkConst ``And.intro) hypTypes[j]! b hs[j]! meets
            let pf := mkAppN (mkConst ``Weigh.bound) #[Ω, ν, L, C, entail, meets]
            let stmt ← mkForallFVars #[Ω, ν, W] (← mkForallFVars hs concl)
            let proof ← mkLambdaFVars #[Ω, ν, W] (← mkLambdaFVars hs pf)
            return (stmt, proof, rows.map (·.1), unused, goal)
  -- `route_weighed`, or `route_weighed_2` and so on if the route was weighed before.
  let base := name.getString! ++ "_weighed"
  let mut checked := Name.str name.getPrefix base
  let mut k := 2
  while (← getEnv).contains checked do
    checked := Name.str name.getPrefix s!"{base}_{k}"
    k := k + 1
  liftCoreM <| addDecl <| .thmDecl { name := checked, levelParams := [], type := stmt, value := proof }
  return { name, used, unused, goal, checked }

/-- Names, joined for a sentence. -/
def joinNames (ns : List Name) (last := "and") : String :=
  match ns.map (toString ∘ short) with
  | [] => ""
  | [a] => a
  | xs => ", ".intercalate xs.dropLast ++ s!" {last} " ++ xs.getLast!

end Weigh

syntax weighLevel := ident " := " ident (" .. " ident)?
/-- `#weigh route with [Premise := likely, Other := tossUp .. veryLikely]`, or
`#weigh route₁, route₂ with [...]` for separate routes to one conclusion. See the top of
`Weigh.lean`. -/
syntax "#weigh " ident,+ " with " "[" weighLevel,* "]" : command

open Weigh in
elab_rules : command
  | `(#weigh $thms,* with [$levels,*]) => do
    let env ← getEnv
    -- Levels as given: premise, low, high.
    let mut given : Array (Name × Strength × Strength) := #[]
    for l in levels.getElems do
      let raw := l.raw
      let level (s : Syntax) : CommandElabM Strength := do
        match Strength.ofName? s.getId with
        | some v => pure v
        | none => throwErrorAt s "levels are doubtful, tossUp, likely, veryLikely, certain"
      let lo ← level raw[2]
      let hi ← if raw[3].getNumArgs > 0 then level raw[3][1] else pure lo
      unless lo ≤ hi do throwErrorAt l "a range runs low .. high"
      given := given.push (raw[0].getId, lo, hi)
    let levelOf (p : Name) : Option (Strength × Strength) :=
      (given.find? (·.1 == short p)).map (·.2)

    let mut routes : Array Route := #[]
    for thm in thms.getElems do
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
      routes := routes.push (← weighRoute name levelOf)
    for r in routes do
      unless r.goal == routes[0]!.goal do
        throwError "{r.name} and {routes[0]!.name} reach different conclusions"

    -- Levels as numbers, at each end.
    let lowOf (p : Name) := ((levelOf p).map (·.1.rank)).getD 4
    let highOf (p : Name) := ((levelOf p).map (·.2.rank)).getD 4
    let conclusion (lv : Name → Nat) := routes.foldl (fun m r => max m (r.level lv)) 0
    let lo := conclusion lowOf
    let hi := conclusion highOf
    let words (n : Nat) := (Strength.ofRank n).words
    let allUsed := routes.foldl (fun acc r =>
      r.used.foldl (fun acc p => if acc.contains p then acc else acc.push p) acc) #[]

    let label := if routes.size == 1 then (short routes[0]!.name).toString
      else s!"{routes.size} routes to one conclusion"
    let range := if lo == hi then "" else s!" ({words hi} at the high ends)"
    let mut out := s!"{label}, weighed by the weakest link\nConclusion: {words lo}{range}."

    -- Each route, and what caps it.
    let capOf (r : Route) : List Name := (r.used.filter (lowOf · == r.level lowOf)).toList
    if routes.size == 1 then
      let r := routes[0]!
      unless r.used.isEmpty do
        out := out ++ s!"\nCapped by: {joinNames (capOf r)} ({words lo})."
      out := out ++ s!"\nChecked: {r.checked.getString!}"
    else
      out := out ++ "\nEach route is enough alone, so the conclusion is as strong as the strongest:"
      let sorted := routes.qsort fun a b => a.level lowOf > b.level lowOf
      for r in sorted do
        out := out ++ s!"\n  • {short r.name}: {words (r.level lowOf)}, capped by \
          {joinNames (capOf r)}. Checked: {r.checked.getString!}"
      let shared := allUsed.filter fun p => routes.all (·.used.contains p)
      unless shared.isEmpty do
        let ceiling := shared.foldl (fun m p => min m (lowOf p)) 4
        let weakestShared := shared.filter (lowOf · == ceiling)
        out := out ++ s!"\nEvery route uses {joinNames shared.toList}. \
          So the routes are less separate than they look: none of them, and no further reason \
          that also uses these, can do better than {words ceiling} \
          (set by {joinNames weakestShared.toList})."

    -- Where to attack: doubting one premise lowers the conclusion.
    let drops := allUsed.filterMap fun p =>
      let after := conclusion fun q => if q == p then 0 else lowOf q
      if after < lo then some (p, after) else none
    for k in [0:lo] do
      let group := (drops.filter (·.2 == k)).toList.map (·.1)
      unless group.isEmpty do
        let held := if k == 0 then "" else " (another route still holds it there)"
        out := out ++ s!"\nDoubt any one of these and the conclusion drops to {words k}{held}: \
          {joinNames group "or"}."
    if drops.isEmpty && routes.size > 1 && lo > 0 then
      out := out ++ "\nNo single premise, doubted, lowers the conclusion: another route holds it up."

    -- What would raise it: for each route, the premises below the next level.
    if lo < 4 then
      let target := lo + 1
      let mut options : Array (List Name) := #[]
      for r in routes do
        let below := (r.used.filter (lowOf · < target)).toList
        unless options.contains below do options := options.push below
      -- Drop options that contain another option.
      let minimal := options.filter fun o =>
        !(options.any fun o' => o' != o && o'.all (o.contains ·))
      let sorted := minimal.qsort fun a b => a.length < b.length
      let describeOption (o : List Name) : String :=
        let granted := o.filter (highOf · ≥ target)
        let note := if granted.isEmpty then ""
          else if granted.length == o.length then " (the high ends already grant this)"
          else s!" (the high ends already grant {joinNames granted})"
        joinNames o ++ note
      let shown := sorted.toList.take 4
      out := out ++ s!"\nTo make it {words target}, raise " ++
        "; or ".intercalate (shown.map describeOption) ++ "."

    -- Long chains.
    let chains := (routes.filterMap fun r =>
      let n := (r.used.filter (lowOf · < 4)).size
      if n ≥ 5 && r.level lowOf > 0 then some (r, n) else none).qsort (·.2 > ·.2)
    unless chains.isEmpty do
      let list := ", ".intercalate (chains.toList.map fun (r, n) => s!"{short r.name} {n}")
      out := out ++ s!"\nLong chains (uncertain premises needed together): {list}. \
        The weakest link doesn't add doubts up, so these are shakier than their level says."

    -- The premises, weakest first.
    out := out ++ "\nPremises, weakest first:"
    for k in [0:5] do
      let atLevel := allUsed.filter (lowOf · == k)
      unless atLevel.isEmpty do
        let mut items : Array String := #[]
        for p in atLevel do
          let doc ← describe env p
          let value := if doc.startsWith "VALUE" then " (a value)" else ""
          let spread := if highOf p != k then s!" (to {words (highOf p)})" else ""
          items := items.push s!"{short p}{spread}{value}"
        out := out ++ s!"\n  {words k}: " ++ ", ".intercalate items.toList

    -- Given but not used.
    let usedShort := allUsed.map short
    let unusedHyps := routes.foldl (fun acc r => r.unused.foldl (fun acc p =>
      if acc.contains (short p) || usedShort.contains (short p) then acc else acc.push (short p))
      acc) #[]
    let unusedGiven := (given.filter fun (p, _, _) =>
      !usedShort.contains p && !unusedHyps.contains p).map (·.1)
    let notUsed := unusedHyps ++ unusedGiven
    unless notUsed.isEmpty do
      out := out ++ s!"\nGiven but not used, so their level doesn't matter: \
        {joinNames notUsed.toList}."
    logInfo out

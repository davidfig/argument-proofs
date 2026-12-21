import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Ratification.Contagion
import Arguments.Government.Ratification.Logrolling
import Arguments.Government.Ratification.Enforcement
import Arguments.Government.Ratification.Boundary
import Arguments.Government.Ratification.Selection

/-! # Bedrock: the indivisible pieces the ratification debate hinges on

This file gathers the atoms found in `Government/Brutus/Cruxes.lean` and the `Ratification/` files. Each atom
is a yes/no question that can't be usefully split further: either evidence would settle it (FACT),
or it is a choice of what a word means (MEANING), or of what matters most (VALUE). The whole case
for the large republic is then written as one Boolean formula over the atoms. Lean checks two
things about it: every atom is pivotal, and the burden is lopsided.

| atom | kind | question | where it came from |
|---|---|---|---|
| `independent` | FACT | Do states catch passions separately, not from one national cause? | Contagion |
| `rare` | FACT | Is a wicked project something most states lean against? | Contagion |
| `tradingHard` | FACT | Is vote-trading hard in the body that actually decides? | Logrolling |
| `fameIsMerit` | FACT | Does being widely known track merit more than wealth? | Selection |
| `dualLoyalty` | FACT | Can a people stay attached to two governments at once? | Enforcement |
| `militiaWins` | FACT | Would the state militias beat a federal army? | Enforcement |
| `umpireNeutral` | FACT | Does the boundary court lack a stake in federal growth? | Boundary |
| `checksOpposed` | FACT | Do the branches stay rivals rather than one party? | Cruxes |
| `filter` | MEANING | Is representation filtering (Madison) rather than mirroring (Brutus)? | VersusMadison, Selection |
| `fearMany` | VALUE | Is faction by the many the greater danger, rather than rule by the few? | Cruxes (crux 3) |

Two earlier atoms are absorbed here. "Where diversity comes from" became `independent`: what
matters is not whether a small republic has many interests, but whether the parts of a large one
fail separately. "Consent as opinion or interest" turned out to decide only Madison's fallback in
Fed 46 ¶3, which the main verdict below doesn't need. -/

namespace Bedrock

structure Atoms where
  independent : Bool
  rare : Bool
  tradingHard : Bool
  fameIsMerit : Bool
  dualLoyalty : Bool
  militiaWins : Bool
  umpireNeutral : Bool
  checksOpposed : Bool
  filter : Bool
  fearMany : Bool
  deriving DecidableEq, Repr

/-- The government can act: its laws run on the people's confidence, not on force (Fed 27,
Brutus IV). -/
def canAct (a : Atoms) : Bool := a.dualLoyalty

/-- It can't become a tyranny: force fails, the boundary holds, the checks stay live (Fed 46, 39,
51; Brutus I, XI). -/
def staysFree (a : Atoms) : Bool := a.militiaWins && a.umpireNeutral && a.checksOpposed

/-- It represents. On the filter reading this needs the elected to be the able. On the mirror
reading, 65 members can't mirror a continent (Brutus III), so it fails whatever the facts. -/
def represents (a : Atoms) : Bool := a.filter && a.fameIsMerit

/-- It guards against the faction one fears most. Against the many: Madison's extended sphere,
which needs independence, rarity and costly trading. Against the few: representatives who are
able, not just rich. -/
def guards (a : Atoms) : Bool :=
  if a.fearMany then a.independent && a.rare && a.tradingHard else a.fameIsMerit

/-- The verdict on the large republic. -/
def accept (a : Atoms) : Bool := canAct a && staysFree a && represents a && guards a

/-- Every atom set Madison's way. -/
def madison : Atoms :=
  ⟨true, true, true, true, true, true, true, true, true, true⟩

theorem madison_accepts : accept madison = true := by decide

/-! ### Every atom is pivotal

Starting from Madison's world and flipping any one atom (except `fearMany`, see below) sinks the
verdict. So none of them is decoration: Madison needs every one. -/

theorem needs_independent : accept { madison with independent := false } = false := by decide
theorem needs_rare : accept { madison with rare := false } = false := by decide
theorem needs_tradingHard : accept { madison with tradingHard := false } = false := by decide
theorem needs_fameIsMerit : accept { madison with fameIsMerit := false } = false := by decide
theorem needs_dualLoyalty : accept { madison with dualLoyalty := false } = false := by decide
theorem needs_militiaWins : accept { madison with militiaWins := false } = false := by decide
theorem needs_umpireNeutral : accept { madison with umpireNeutral := false } = false := by decide
theorem needs_checksOpposed : accept { madison with checksOpposed := false } = false := by decide
theorem needs_filter : accept { madison with filter := false } = false := by decide

/-- `fearMany` is the exception. Flipping it alone keeps the verdict, because in Madison's world
`fameIsMerit` also covers the danger from the few. It is pivotal elsewhere: when the extended
sphere fails, it decides whether that failure matters. -/
theorem fearMany_alone_harmless : accept { madison with fearMany := false } = true := by decide
theorem fearMany_pivotal_elsewhere :
    accept { madison with rare := false } = false ∧
    accept { madison with rare := false, fearMany := false } = true := by decide

/-! ### The burden is lopsided

Madison needs all nine of the other atoms to land his way. Brutus needs only one of them to land
his. Counting every combination of the ten atoms: -/

def allAtoms : List Atoms := Id.run do
  let mut out := []
  for n in List.range 1024 do
    let b (i : Nat) : Bool := (n >>> i) % 2 == 1
    out := ⟨b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9⟩ :: out
  return out

/-- Of the 1024 possible worlds, the large republic passes in 9. This one is checked by compiled
code (`native_decide`) rather than the kernel, which runs out of depth on 1024 cases. So it trusts
the compiler as well as the kernel. -/
theorem accepted_worlds : (allAtoms.filter accept).length = 9 := by native_decide

/-! Why 9: the six atoms in `canAct`, `staysFree` and `represents` (`dualLoyalty`, `militiaWins`,
`umpireNeutral`, `checksOpposed`, `filter`, `fameIsMerit`) must all be true. Then if you fear the
few, any of the 8 settings of `independent`, `rare` and `tradingHard` will do. If you fear the many,
only the one where all three are true will. 8 + 1 = 9, under 1% of worlds.

What this does **not** show: that Madison is probably wrong. The atoms are not coin flips, and
several are correlated. What it shows is the *shape* of the debate. Madison is defending a
conjunction and Brutus attacking it, which is why the Anti-Federalists could win arguments without
agreeing with each other: each needed only one leak.

Note the asymmetry inside the count. Someone who fears the few (Brutus's VALUE) needs *fewer* of
Madison's facts to accept the plan, because Fed 10's whole extended-sphere machinery becomes
irrelevant to them. Their case turns on the single fact `fameIsMerit`, the one Brutus III attacks
directly. Brutus picked the right target for his value.

### Correlated atoms: one tension inside Madison's own case

`independent` (Fed 10: the parts fail separately) and `dualLoyalty` (Fed 27: the national
government enters everyday life and wins attachment) pull against each other. The more the people
become one nation, the better laws run, and the more passions spread nationally. -/

/-- INVENTED link: if national attachment makes the states move together, then anyone who fears the
many can't accept the plan. -/
theorem integration_tension (a : Atoms) (fears : a.fearMany = true)
    (link : a.dualLoyalty = true → a.independent = false) : accept a = false := by
  cases a with
  | mk i r t f d m u c fl fm =>
    simp only at fears link
    subst fears
    cases d <;> cases i <;> simp_all [accept, canAct, guards]

/-- So Madison has to argue the link is weak: Americans can be loyal to the nation while their
passions stay local. Federalist 46's "local spirit" of representatives is his evidence that
passions stay local. Federalist 27's "intermingled" national government is his hope that
loyalty goes national. The two essays bet on opposite sides of one correlation. -/
theorem without_link_fine : accept madison = true := madison_accepts

/-! ## The record -/

@[argument] def record : Argument where
  title := "What the ratification debate rests on"
  area := `Areas.government
  question := "If you kept asking why, where would the argument over the Constitution stop?"
  says := "At ten questions: eight facts, one meaning and one value. The case for a large republic needs nearly all of them to go its way, and its opponents need only one."
  steps := [
    { verdict := .follows, by_ := ``madison_accepts,
      says := "With every question answered Madison's way, the plan is acceptable." },
    { verdict := .fails, by_ := ``needs_independent,
      says := "Flip any one of nine and it isn't. For example, if states catch passions together." },
    { verdict := .follows, by_ := ``fearMany_pivotal_elsewhere,
      says := "Whether you fear the many or the few matters only when the large republic fails to calm the many." },
    { verdict := .follows, by_ := ``accepted_worlds,
      says := "It passes in 9 of 1024 combinations. That shows the shape of the debate, not the odds." },
    { verdict := .follows, by_ := ``integration_tension,
      says := "If loyalty to the nation makes the states move together, anyone who fears the many can't accept it." }]
  opponent := "A real choice compares plans. The Articles of Confederation might pass in even fewer."
  endings := [
    .fact "Can people be loyal to two governments at once?",
    .fact "Do the branches stay rivals?",
    .value "Is it worse to be ruled by the few or by the many?"]

end Bedrock

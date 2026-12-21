import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Premises

/-! Federalist No. 10, with the first pass's premises broken into smaller ones.
Each property describes the world after method `m` is used. -/

namespace Federalist10.Detailed

axiom Method : Type
axiom Cures : Method → Prop
axiom Possible : Method → Prop
axiom Acceptable : Method → Prop
axiom Liberty : Method → Prop
axiom OpinionsDiffer : Method → Prop
axiom ReasonFallible : Method → Prop
axiom CausesPresent : Method → Prop
axiom PoliticalLife : Method → Prop
axiom WorseThanFaction : Method → Prop

def RemovesCauses (m : Method) : Prop := ¬ CausesPresent m
def ControlsEffects (m : Method) : Prop := Cures m ∧ CausesPresent m

/-- Faction can't exist without liberty (air to fire). -/
axiom air_to_fire : ∀ m, CausesPresent m → Liberty m
/-- Free people who disagree always have the causes of faction among them. -/
axiom liberty_and_difference_suffice : ∀ m, Liberty m → OpinionsDiffer m → CausesPresent m
/-- FACT: nothing we can do makes human reason infallible. -/
axiom reason_stays_fallible : ∀ m, Possible m → ReasonFallible m
/-- FACT: fallible people who are free to think will disagree. -/
axiom free_minds_differ : ∀ m, ReasonFallible m → Liberty m → OpinionsDiffer m
/-- Without liberty there is no political life. -/
axiom liberty_essential : ∀ m, ¬ Liberty m → ¬ PoliticalLife m
/-- VALUE: losing political life is worse than faction. -/
axiom political_life_matters : ∀ m, ¬ PoliticalLife m → WorseThanFaction m
/-- VALUE: a cure worse than the disease isn't acceptable. -/
axiom no_worse_cure : ∀ m, WorseThanFaction m → ¬ Acceptable m

/-- Was a premise in `Simple`. True by definition here. -/
theorem two_cures (m : Method) (c : Cures m) : RemovesCauses m ∨ ControlsEffects m := by
  by_cases h : CausesPresent m
  · exact Or.inr ⟨c, h⟩
  · exact Or.inl h

/-- Was a premise in `Simple`. -/
theorem two_ways_to_remove (m : Method) (r : RemovesCauses m) :
    ¬ Liberty m ∨ ¬ OpinionsDiffer m := by
  by_cases hl : Liberty m
  · exact Or.inr (fun hd => r (liberty_and_difference_suffice m hl hd))
  · exact Or.inl hl

/-- Was a premise in `Simple`. -/
theorem destroying_liberty_unacceptable (m : Method) (h : ¬ Liberty m) : ¬ Acceptable m :=
  no_worse_cure m (political_life_matters m (liberty_essential m h))

/-- Making everyone think alike is only possible by destroying liberty. -/
theorem uniformity_costs_liberty (m : Method) (p : Possible m) (u : ¬ OpinionsDiffer m) :
    ¬ Liberty m :=
  fun hl => u (free_minds_differ m (reason_stays_fallible m p) hl)

/-- Any possible, acceptable cure works by controlling effects. -/
theorem must_control_effects (m : Method)
    (c : Cures m) (p : Possible m) (ok : Acceptable m) : ControlsEffects m := by
  rcases two_cures m c with r | h
  · rcases two_ways_to_remove m r with nl | u
    · exact absurd ok (destroying_liberty_unacceptable m nl)
    · exact absurd ok (destroying_liberty_unacceptable m (uniformity_costs_liberty m p u))
  · exact h

#premises two_cures
#premises must_control_effects

/-! ## The record -/

@[argument] def record : Argument where
  title := "Under \"faction can't be removed\""
  area := `Areas.government
  partOf := some `Federalist10.Simple.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "What do its premises rest on?"
  says := "Some of the premises turn out to follow from smaller ones, and one was true by definition all along."
  steps := [
    { verdict := .follows, by_ := ``two_cures,
      says := "\"Two ways to cure faction\" is true by definition, so there's nothing in it to argue about." },
    { verdict := .follows, by_ := ``uniformity_costs_liberty,
      says := "Making everyone think alike is possible only by destroying liberty." },
    { verdict := .follows, by_ := ``must_control_effects,
      says := "So any possible, acceptable cure works by controlling the effects." }]
  opponent := "Liberty comes in degrees, and a little less of it might be worth it."
  endings := [
    .value "Losing political life is worse than faction.",
    .fact "Fallible people who are free to think will disagree."]

end Federalist10.Detailed

import Arguments.Core.Tools
import Arguments.Core.Record

/-! Madison's conclusion from one value, on one screen. Nothing is assumed outside the theorem.

`Wronged` can be read two ways, and the proof is the same for both:
- protection: people are open to abuse
- equality: people are treated as lesser -/

namespace Federalist10

theorem one_value (Regime : Type)
    (Acceptable Wronged PeopleRule Free Disagree Faction MajorityUnites InPerson Large :
      Regime → Prop)
    -- the value
    (no_one_wronged    : ∀ r, Acceptable r → ¬ Wronged r)
    -- what "the people rule" means
    (ruling_needs_freedom : ∀ r, PeopleRule r → Free r)
    -- the facts
    (unremovable_rulers_wrong : ∀ r, ¬ PeopleRule r → Wronged r)
    (free_people_disagree     : ∀ r, Free r → Disagree r)
    (disagreement_breeds_faction : ∀ r, Disagree r → Faction r)
    (small_majorities_unite   : ∀ r, ¬ Large r → MajorityUnites r)
    (united_factions_wrong    : ∀ r, PeopleRule r → Faction r → MajorityUnites r → Wronged r)
    (in_person_means_small    : ∀ r, InPerson r → ¬ Large r) :
    ∀ r, Acceptable r → PeopleRule r ∧ Faction r ∧ Large r ∧ ¬ InPerson r := by
  intro r ok
  have safe : ¬ Wronged r := no_one_wronged r ok
  have people : PeopleRule r :=
    Classical.byContradiction fun no => safe (unremovable_rulers_wrong r no)
  have faction : Faction r :=
    disagreement_breeds_faction r (free_people_disagree r (ruling_needs_freedom r people))
  have large : Large r :=
    Classical.byContradiction fun small =>
      safe (united_factions_wrong r people faction (small_majorities_unite r small))
  have representatives : ¬ InPerson r := fun inPerson => in_person_means_small r inPerson large
  exact ⟨people, faction, large, representatives⟩

#print axioms one_value

/-- The value by itself proves nothing about regimes: without the facts, a small republic passes. -/
theorem value_alone_is_not_enough :
    ¬ ∀ (Regime : Type) (Acceptable Wronged Large : Regime → Prop),
      (∀ r, Acceptable r → ¬ Wronged r) → ∀ r, Acceptable r → Large r := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) (fun _ => False) (fun _ _ no => no) () trivial

/-! ## The record -/

@[argument] def oneValueRecord : Argument where
  title := "The large republic from one value"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  question := "How little does Madison's conclusion need?"
  says := "One value and a handful of facts: an acceptable government leaves no one wronged."
  steps := [
    { verdict := .follows, by_ := ``one_value,
      says := "If no one may be wronged, then given the facts, an acceptable government is a large republic." },
    { verdict := .fails, by_ := ``value_alone_is_not_enough,
      says := "The value alone proves nothing about size. The facts do that work." }]
  opponent := "The value is easy to agree with because \"wronged\" is two things: open to abuse, and treated as lesser."
  endings := [
    .meaning "What counts as being wronged?"]

end Federalist10

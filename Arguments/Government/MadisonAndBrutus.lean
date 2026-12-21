import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Brutus.One
import Arguments.Government.Federalist10.Deeper.Power
import Arguments.Government.Federalist10.Whole

/-! Madison and Brutus, restated on one shared phrase: someone could harm the others and nobody
could stop them. Until now each file had its own words, so neither could check the other. -/

namespace MadisonAndBrutus
open Phrases Federalist10.Deeper.Power

/-- Brutus fears the few in a large country and Madison the many in a small one, and it's the same
complaint. If both are right about the facts, every size of government leaves someone unstopped. -/
theorem no_size_is_enough {Regime : Type} (Large : Regime → Prop) (society : Regime → Society)
    (officers people majority : (r : Regime) → (society r).Group)
    (officers_gain : ∀ r, (society r).couldGain (officers r) ∧ (society r).hasPower (officers r))
    (majority_gains : ∀ r, (society r).couldGain (majority r) ∧ (society r).hasPower (majority r))
    -- FACT (Brutus): in a large country only the people could stop the officers, and they can't
    (brutus : ∀ r, Large r → (∀ h, (society r).checks h (officers r) → h = people r) ∧
      ¬ (society r).checks (people r) (officers r))
    -- FACT (Madison): in a small one nothing stops the majority
    (madison : ∀ r, ¬ Large r → ∀ h, ¬ (society r).checks h (majority r)) :
    ∀ r, SomeoneCouldHarmUnstopped (society r) := fun r =>
  (Classical.em (Large r)).elim
    (fun large => unremovable_rulers _ _ _ (officers_gain r).1 (officers_gain r).2
      (brutus r large).1 (brutus r large).2)
    (fun small => united_majority _ _ (majority_gains r).1 (majority_gains r).2 (madison r small))

open Brutus in
/-- Brutus's fourth reason, on the shared phrase. It no longer needs "power nobody can call to
account is abused": if being *open* to abuse is already the complaint, he can drop his claim about
what rulers will do. That was the claim an opponent could most easily deny. -/
theorem brutus_needs_less (w : World) (society : w.Regime → Society)
    (reach : PowersReachEverything w) (inTheWay : StatesInTheWay w) (expands : PowerExpands w)
    (large : OneGovernmentIsLarge w) (escapes : DistanceEscapesControl w)
    -- MEANING: officers nobody can call to account are someone who could harm the rest unstopped
    (unanswerable : ∀ r, ¬ w.Answerable r → SomeoneCouldHarmUnstopped (society r))
    -- VALUE, both men's: an acceptable government leaves nobody unstopped
    (safe : ∀ r, w.Acceptable r → ¬ SomeoneCouldHarmUnstopped (society r)) :
    ¬ w.Acceptable w.us := fun ok =>
  safe _ ok (unanswerable _ (escapes _ (one_large_government w reach inTheWay expands large)))

/-- They share a fact, though each wrote it down differently: a large country can't be governed by
its people meeting in person. Madison's "direct means small" says exactly this. -/
theorem same_fact_about_meeting (w : Federalist10.Whole.World) :
    Federalist10.Whole.DirectMeansSmall w ↔ TooLargeToMeet w.large (fun r => ¬ w.representative r) :=
  ⟨fun h r large direct => h r direct large, fun h r direct large => h r large direct⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Madison and Brutus on one shared idea"
  area := `Areas.power
  partOf := some `MadisonVsBrutus.record
  question := "What happens when both are written in the same words?"
  says := "They have the same complaint, aimed at different people: someone could harm the rest and nobody could stop them."
  steps := [
    { verdict := .follows, by_ := ``no_size_is_enough,
      says := "If both are right about the facts, no size of country is enough." },
    { verdict := .breaks, by_ := ``brutus_needs_less,
      says := "Brutus doesn't need his claim that unchecked power will be abused. That was the one easiest to deny." },
    { verdict := .follows, by_ := ``same_fact_about_meeting,
      says := "They also share a fact: a large country can't meet in person." }]
  opponent := "Writing them in one vocabulary may erase what they disagreed about."
  endings := [
    .fact "Can officers in a large country be checked by anyone but the people?"]

end MadisonAndBrutus

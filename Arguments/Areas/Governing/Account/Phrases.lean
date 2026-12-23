import Arguments.Areas.Governing.Table

/-! ## Called to account

`ABadRulerWouldGo` asks what happens *if* enough people object. Brutus (No. 1, ¶26 and ¶28) says
that in a very large republic the people never get that far. They would know "very few of their
rulers" and little of what they do. And people far apart, who "would not know one another's mind",
could not move together. So whether a ruler answers for misconduct turns on more than the rule for
removing them. It also turns on who would learn of the misconduct, and who would know that others
had learned of it too. -/

namespace Phrases
variable {n : Nat} (g : Regime n)

/-- If the ruler ruled badly, those who would find out, and know that others had, would be enough to
remove them, or to replace whoever is meant to. -/
@[phrase "answerable"]
def CalledToAccount : Prop :=
  g.removed (movers g) = true ∨ g.keepersReplaced (movers g) = true

instance (g : Regime 5) : Decidable (CalledToAccount g) := by unfold CalledToAccount; infer_instance

/-- A fair rule for removal is enough, once three quarters would learn and know that others had. -/
theorem fair_rule_and_word_spreads (fair : ABadRulerWouldGo g) (spreads : WordWouldGetOut g) :
    CalledToAccount g :=
  fair _ spreads

end Phrases

/-! ## Cases -/

namespace Cases
open Phrases

/-- The rule allows removal and the people would learn, yet the ruler stays: the rule on paper isn't
the ruler answering. -/
theorem paper_is_not_enough : ABadRulerWouldGo votedOutButNobodyHears ∧
    ¬ CalledToAccount votedOutButNobodyHears := by decide

/-- Knowing isn't enough either: everyone learns, nobody knows the others did, and the ruler stays. -/
theorem knowing_alone_is_not_enough : (∀ p, everyoneHearsAlone.learns p = true) ∧
    ¬ CalledToAccount everyoneHearsAlone := by decide

theorem heard_and_voted_out : CalledToAccount votedOutAndEveryoneHears := by decide

end Cases

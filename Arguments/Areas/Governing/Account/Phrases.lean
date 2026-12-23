import Arguments.Areas.Governing.Table

/-! ## Called to account

`ABadRulerWouldGo` asks what happens *if* enough people object. Brutus (No. 1, ¶26 and ¶28) says
that in a very large republic the people never get that far. They would know "very few of their
rulers" and little of what they do. And people far apart, who "would not know one another's mind",
could not move together. So whether a ruler answers for misconduct turns on more than the rule for
removing them. It also turns on who would learn of the misconduct, and who would know that others
had learned of it too. -/

/-- A regime, plus what its people would come to know if the ruler ruled badly. -/
structure Watched (n : Nat) extends Regime n where
  /-- Who would learn that the ruler was ruling badly. -/
  learns : Fin n → Bool
  /-- Who would also know that enough others had learned for moving against the ruler to be worth it. -/
  knowsOthersKnow : Fin n → Bool

namespace Phrases
variable {n : Nat} (g : Watched n)

/-- Who would move against a bad ruler: those who learn of it, and know others have too. -/
def movers : Fin n → Bool := fun p => g.learns p && g.knowsOthersKnow p

/-- If the ruler ruled badly, those who would find out, and know that others had, would be enough to
remove them, or to replace whoever is meant to. -/
@[phrase "answerable"]
def CalledToAccount : Prop :=
  g.removed (movers g) = true ∨ g.keepersReplaced (movers g) = true

instance (g : Watched 5) : Decidable (CalledToAccount g) := by unfold CalledToAccount; infer_instance

/-- A fair rule for removal is enough, once three quarters would learn and know that others had. -/
theorem fair_rule_and_word_spreads (fair : ABadRulerWouldGo g.toRegime)
    (spreads : 3 * n ≤ 4 * count (movers g)) : CalledToAccount g :=
  fair _ spreads

end Phrases

/-! ## Cases -/

namespace Cases
open Phrases

/-- Most people can vote the ruler out, and the misconduct would be in every paper. Everyone would
know, and know that everyone else did. CLEAR: answerable. -/
@[clear_case] def votedOutAndEveryoneHears : Watched 5 :=
  { toRegime := .of mostCanRemoveThem true 4 .noExcuse
    learns := fun _ => true, knowsOthersKnow := fun _ => true }

/-- Most people can vote the ruler out, but the misconduct happens far away and nobody would hear of
it. CLEAR: not answerable, whatever the rule says. -/
@[clear_case] def votedOutButNobodyHears : Watched 5 :=
  { toRegime := .of mostCanRemoveThem true 4 .noExcuse
    learns := fun _ => false, knowsOthersKnow := fun _ => false }

/-- Most people can vote the ruler out, and everyone would hear, but each would hear alone and
think they were the only one who minded: Brutus's Georgia and New Hampshire. CLEAR: not answerable.
Whether a real country is like this is a question of fact, and it's Brutus's premise, not this case. -/
@[clear_case] def everyoneHearsAlone : Watched 5 :=
  { toRegime := .of mostCanRemoveThem true 4 .noExcuse
    learns := fun _ => true, knowsOthersKnow := fun _ => false }

/-- The rule allows removal and the people would learn, yet the ruler stays: the rule on paper isn't
the ruler answering. -/
theorem paper_is_not_enough : ABadRulerWouldGo votedOutButNobodyHears.toRegime ∧
    ¬ CalledToAccount votedOutButNobodyHears := by decide

/-- Knowing isn't enough either: everyone learns, nobody knows the others did, and the ruler stays. -/
theorem knowing_alone_is_not_enough : (∀ p, everyoneHearsAlone.learns p = true) ∧
    ¬ CalledToAccount everyoneHearsAlone := by decide

theorem heard_and_voted_out : CalledToAccount votedOutAndEveryoneHears := by decide

end Cases

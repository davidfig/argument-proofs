import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Federalist10.Deeper.Disagreement

/-! The three disputes left after `Power`. None is about Madison in particular. -/

namespace Federalist10.Deeper.OpenQuestions

/-! ## Should we guard against possible abuse, or only actual abuse? -/

/-- Suppose you only care about actual abuse, and decide whom to leave unchecked from what you
can see beforehand. If a kind ruler and a cruel one look the same, you have to check both. So
someone who cares only about actual abuse still ends up guarding against possible abuse. -/
theorem must_check_the_kind_one_too (Ruler Evidence : Type) (cruel : Ruler → Prop)
    (looks : Ruler → Evidence) (leaveUnchecked : Evidence → Prop) (kindOne cruelOne : Ruler)
    (never_trust_a_cruel_one : ∀ r, leaveUnchecked (looks r) → ¬ cruel r)
    (is_cruel : cruel cruelOne) (look_the_same : looks kindOne = looks cruelOne) :
    ¬ leaveUnchecked (looks kindOne) :=
  fun trusted => never_trust_a_cruel_one cruelOne (look_the_same ▸ trusted) is_cruel

/-! ## Does conscience count as a check?

`stops c x` means check `c` works in situation `x`. -/

def Covered {Check Situation : Type} (stops : Check → Situation → Prop) (have_ : Check → Prop) :=
  ∀ x, ∃ c, have_ c ∧ stops c x

/-- A check that only works where one you already have works adds nothing. -/
theorem same_blind_spots_add_nothing {Check Situation : Type}
    (stops : Check → Situation → Prop) (old new : Check)
    (new_works_only_where_old_does : ∀ x, stops new x → stops old x)
    (both_cover : Covered stops (fun c => c = old ∨ c = new)) :
    Covered stops (fun c => c = old) := by
  intro x
  have ⟨c, which, works⟩ := both_cover x
  cases which with
  | inl h => exact ⟨old, rfl, h ▸ works⟩
  | inr h => exact ⟨old, rfl, new_works_only_where_old_does x (h ▸ works)⟩

/-- Two checks that each fail somewhere can still cover everything, if they fail in different
places. So conscience can count, as long as it holds where the other checks don't. -/
theorem different_blind_spots_can_cover :
    ∃ stops : Bool → Bool → Prop, (∀ c, ∃ x, ¬ stops c x) ∧ Covered stops (fun _ => True) := by
  refine ⟨fun c x => c = x, ?_, ?_⟩
  · intro c
    exact ⟨!c, by cases c <;> simp⟩
  · intro x
    exact ⟨x, trivial, rfl⟩

/-! ## Which questions need one answer for everyone? -/

open Disagreement

/-- "Which questions need one answer for everyone?" needs one answer for everyone itself. So if
people disagree about it, there's something to fight over, however much is left to each person. -/
theorem no_way_out_of_politics (p : Politics) (whichQuestionsAreShared : p.Question)
    (it_binds_everyone : p.decidedForAll whichQuestionsAreShared)
    (people_disagree_about_it : p.disagree whichQuestionsAreShared) : WorthFightingOver p :=
  ⟨whichQuestionsAreShared, people_disagree_about_it, it_binds_everyone⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Three questions left over about checks"
  area := `Areas.power
  partOf := some `Federalist10.Deeper.Power.record
  question := "Should we guard against abuse that may never come?"
  says := "If you can't tell a kind ruler from a cruel one beforehand, you have to check both. Two weak checks can cover for each other if they fail in different places."
  steps := [
    { verdict := .follows, by_ := ``must_check_the_kind_one_too,
      says := "Caring only about actual abuse still means checking the kind ruler." },
    { verdict := .fails, by_ := ``same_blind_spots_add_nothing,
      says := "A second check with the same blind spots adds nothing." },
    { verdict := .follows, by_ := ``different_blind_spots_can_cover,
      says := "Two that fail in different places can cover everything." },
    { verdict := .follows, by_ := ``no_way_out_of_politics,
      says := "\"Which questions need one answer?\" needs one answer itself." }]
  opponent := "Checks cost something, and a kind ruler tied down can do less good."
  endings := [
    .fact "Do the checks we have fail in the same places?",
    .value "How much good is worth giving up for safety?"]

end Federalist10.Deeper.OpenQuestions

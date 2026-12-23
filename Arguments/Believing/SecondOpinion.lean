import Arguments.Areas.Evidence.Reason.Claims
import Arguments.Areas.Evidence.Weight.Phrases
import Arguments.Believing.TenPeople

/-! "A second opinion that agrees is worth as much as the first."

When is agreement worth what it seems to be worth? This takes the answer from `TenPeople.lean`, that a copy
adds nothing and someone who saw it for themselves adds something, and asks how much. A second voice is
measured against what it would add if it were all you'd heard: in full, for less, or for more. -/

namespace Believing.SecondOpinion
open Phrases Cases Evidence

/-! ## In full, when nothing links them but the truth -/

/-- In this case nothing that would mislead one witness would mislead the other, so nothing links the two
but the truth. That's built into the case: seeing it for yourself doesn't ensure it, since two people can
look through the same fog. -/
theorem second_is_independent : OnlyTheTruthLinksThem secondWitness := by
  unfold OnlyTheTruthLinksThem; decide +kernel

/-- So their word counts in full. On its own it would take even odds to 2 to 1; after the first witness it
takes 2 to 1 to 4 to 1. -/
theorem second_counts_in_full : AddsItsFullWeight secondWitness :=
  independent_adds_its_full_weight _ (by decide +kernel) second_is_independent

/-! ## Less, or more, when they share mistakes -/

/-- Two students of one teacher share some mistakes, among them saying it's so when it isn't. The second adds something, and less than if they'd been
the only one asked: 2 to 1 becomes 5 to 2, not 4 to 1. -/
theorem same_teacher_counts_for_less : MoreLikelyThanBefore sameTeacher ∧ AddsLessThanAlone sameTeacher ∧
    ¬ OnlyTheTruthLinksThem sameTeacher := by
  unfold MoreLikelyThanBefore AddsLessThanAlone OnlyTheTruthLinksThem
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Someone who'd repeat it whatever counts for nothing, which is less than they'd count alone. -/
theorem repeater_counts_for_less : AddsLessThanAlone nineRepeatIt := by
  unfold AddsLessThanAlone; decide +kernel

/-- Sharing mistakes can go further than that. The two suspects each count for something alone, and the
second, after the first, counts against it. -/
theorem matching_stories_count_against : MoreLikelyThanBefore (matchingStories true false) ∧
    MoreLikelyThanBefore (matchingStories false false) ∧ AddsLessThanAlone (matchingStories true true) ∧
    (weightGiven (matchingStories true true)).1 < (weightGiven (matchingStories true true)).2 := by
  unfold MoreLikelyThanBefore AddsLessThanAlone
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Sharing mistakes doesn't always cost. Two radiologists taught to miss the same faint tumors are wrong
together just as often as the two students, and the second counts for more than alone: 2 to 1 becomes 6 to 1,
not 4 to 1. When both see a tumor, the blind spot they share isn't a reason to doubt them. -/
theorem shared_misses_count_for_more : AddsMoreThanAlone sharedBlindSpot ∧ ¬ OnlyTheTruthLinksThem sharedBlindSpot ∧
    (count fun w => sharedBlindSpot.says 0 w != yesOrNo (sharedBlindSpot.isSo w) &&
      sharedBlindSpot.says 1 w != yesOrNo (sharedBlindSpot.isSo w)) =
    (count fun w => sameTeacher.says 0 w != yesOrNo (sameTeacher.isSo w) &&
      sameTeacher.says 1 w != yesOrNo (sameTeacher.isSo w)) := by
  unfold AddsMoreThanAlone OnlyTheTruthLinksThem
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- "A second voice that agrees always counts in full": as much as it would if it were all you'd heard. -/
def AgreementCountsInFull : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), (∃ p, h.before p = some .saysSo) →
    (∀ p, h.now p = none ∨ h.now p = some .saysSo) → AddsItsFullWeight h

theorem agreement_doesnt_always_count_in_full : ¬ AgreementCountsInFull := fun full => by
  have := full sameTeacher ⟨0, rfl⟩ (fun p => by
    match p with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl)
  revert this; unfold AddsItsFullWeight; decide +kernel

/-! ## And what you'd need to know

How much a second "yes" is worth doesn't turn on how often the two are wrong together. It turns on two
things, kept apart: when it isn't so and the first says it is, how often the second says so too; and the
same when it is so. Shared false alarms make agreement worth less. Shared misses don't, and can make it worth
more. These are facts about the two of them, and a record of times when the truth came out is a sample of
them, not proof.

At the far end is a copy. -/

/-- If they'd give the same answer in every way things might be, and you know it, the second counts for
nothing, however good each is alone. -/
theorem wrong_together_counts_once (s : Settings) (h : Hearing 2 ways) (r : h.seems = h.says)
    (first : h.before 0 = some .saysSo) (same : ∀ p, h.now p = none ∨ h.now p = some .saysSo)
    (wrong : Fin ways → Bool) (sameMistakes : ∀ p w, h.says p w = yesOrNo (wrong w != h.isSo w)) :
    ¬ (moreReasons s).moreReason h :=
  same_mistakes_are_copies s h r first same wrong sameMistakes

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"A second opinion that agrees is worth as much as the first\""
  area := `Areas.evidence
  partOf := some `Believing.record
  question := "How much does a second person who agrees add to the first?"
  says := "A second person who agrees adds as much reason as they would have alone."
  steps := [
    { verdict := .follows, by_ := ``independent_adds_its_full_weight,
      says := "If nothing links them but the truth, and you weren't already certain, the second counts in full: independent witnesses multiply the odds." },
    { verdict := .follows, by_ := ``second_counts_in_full,
      says := "A second witness who saw it for themselves takes 2 to 1 to 4 to 1." },
    { verdict := .fails, by_ := ``agreement_doesnt_always_count_in_full,
      says := "But a second voice doesn't always count in full." },
    { verdict := .splits, by_ := ``same_teacher_counts_for_less,
      says := "Two students of one teacher share mistakes. The second adds something, and less: 2 to 1 becomes 5 to 2, not 4 to 1." },
    { verdict := .follows, by_ := ``repeater_counts_for_less,
      says := "Someone who'd repeat it whatever adds nothing at all." },
    { verdict := .splits, by_ := ``shared_misses_count_for_more,
      says := "Which mistakes they share matters, not how many. Two radiologists who miss the same faint tumors are wrong together as often as the students, and the second counts for more: 2 to 1 becomes 6 to 1." },
    { verdict := .follows, by_ := ``matching_stories_count_against,
      says := "And agreeing too well can count against it." },
    { verdict := .follows, by_ := ``Phrases.counts_for_less_iff,
      says := "Exactly when it counts for less is known. Medicine measures how often two tests come up together beyond chance, once for the ill and once for the well. The second counts for less when that's greater, for its size, where it isn't so." },
    { verdict := .follows, by_ := ``wrong_together_counts_once,
      says := "Two who'd answer the same in every case, and are known to, are worth one, however good each is." }]
  opponent := "You can't know which mistakes they share, so in practice you count heads."
  endings := [
    .fact "How often do two AIs both accept something false? Gorbett, Shaham and Jana (\"Decomposing and Detecting Shared Error Across Models\", 2026, https://arxiv.org/abs/2611.38906) measured it. On three of their datasets, 8 to 37% of what two models both accepted was false.",
    .fact "When it isn't so and one says it is, how often does the other? Past cases where the truth came out give a sample, not the answer.",
    .model "Several AIs trained the same way are students of one teacher. Before counting their agreement, measure how often they raise the same false alarms. Shared blind spots don't count against a yes.",
    .proved "How much two agreeing are worth, given how good each is and how often they come together on each side. The formula is from medical testing (Subtil, Oliveira and Pacheco, 2016).",
    .model "Someone who knows what the first said, and says it partly because of that."]
  adds := [`Phrases.AddsItsFullWeight, `Phrases.AddsLessThanAlone, `Phrases.AddsMoreThanAlone, `Cases.sameTeacher, `Evidence.SameTeacher,
    `Cases.sharedBlindSpot, `Evidence.SharedBlindSpot]
  stage := .challenged

end Believing.SecondOpinion

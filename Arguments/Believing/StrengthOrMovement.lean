import Arguments.Areas.Evidence.HowMuch.Claims
import Arguments.Believing.SecondOpinion

/-! "They both said the same thing, so the second counts for more."

A drunk witness gives a full number plate. Then a teenager who makes things up, and can't have heard it, gives the
same one. Does the teenager's word count for more because it matches, or would it have counted as much alone?

This came out of a blind test (`experiments/believing/`): the case's writer said "more" and the library said "in
full". They were talking about two different things. David agreed to keep the two apart, 2026-12-23. -/

namespace Believing.StrengthOrMovement
open Phrases Cases Evidence

/-! ## The teenager -/

theorem plate_unlinked : OnlyTheTruthLinksThem matchingPlate := by unfold OnlyTheTruthLinksThem; decide +kernel

/-- Nothing links the two witnesses but the truth, so the teenager's word is as strong as it would be alone. -/
theorem teenager_is_as_strong : AddsItsFullWeight matchingPlate :=
  independent_adds_its_full_weight _ (by decide +kernel) plate_unlinked

/-- And it moves you further than it would alone. The drunk took you from 1 in 17 to even, and the teenager takes
you from there to 4 in 5. Alone the teenager would take you from 1 in 17 to 1 in 5. -/
theorem teenager_moves_you_more : MovesYouMoreThanAlone matchingPlate :=
  (moves_you_more_iff _ plate_unlinked (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)

/-! ## The second laboratory -/

theorem laboratories_unlinked : OnlyTheTruthLinksThem twoLaboratories := by unfold OnlyTheTruthLinksThem; decide +kernel
theorem rare_unlinked : OnlyTheTruthLinksThem twoLaboratoriesRare := by unfold OnlyTheTruthLinksThem; decide +kernel

/-- The second test is as strong as the first, however common the condition is. -/
theorem laboratory_is_as_strong : AddsItsFullWeight twoLaboratories ∧ AddsItsFullWeight twoLaboratoriesRare :=
  ⟨independent_adds_its_full_weight _ (by decide +kernel) laboratories_unlinked,
   independent_adds_its_full_weight _ (by decide +kernel) rare_unlinked⟩

/-- When one person in five has the condition, the second test moves you less than it would alone. When it's one in
25, the same second test moves you more. So the difference isn't between laboratories and teenagers. It's where you
start. -/
theorem it_depends_where_you_start : MovesYouLessThanAlone twoLaboratories ∧ MovesYouMoreThanAlone twoLaboratoriesRare :=
  ⟨(moves_you_less_iff _ laboratories_unlinked (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel),
   (moves_you_more_iff _ rare_unlinked (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)⟩

/-! ## So neither idea will do for both -/

/-- The writer of the blind test said the teenager counts for more and the laboratory counts in full. Going by
strength gets the laboratory right and not the teenager. Going by movement gets the teenager right and not the
laboratory. -/
theorem neither_idea_gives_both : (AddsItsFullWeight matchingPlate ∧ AddsItsFullWeight twoLaboratories) ∧
    (MovesYouMoreThanAlone matchingPlate ∧ MovesYouLessThanAlone twoLaboratories) :=
  ⟨⟨teenager_is_as_strong, laboratory_is_as_strong.1⟩, teenager_moves_you_more, it_depends_where_you_start.1⟩

/-! ## "But the match shows the teenager was honest"

It does, and that doesn't make their word about the plate any stronger. -/

/-- The same witnesses, asked something else: is the teenager telling the truth this time? They are if they name the
plate when it's the one, or if they name another when it's another and they haven't made it up. `drunkFirst` is
whether you'd already heard the drunk. -/
def honestThisTime (drunkFirst : Bool) : Hearing 2 680 where
  isSo w := if w.val < 40 then w.val / 2 % 5 == 0 else 1 ≤ (w.val - 40) / 32 && (w.val - 40) / 32 ≤ 4
  says := matchingPlate.says
  before p := if drunkFirst && p == 0 then some .saysSo else none
  now := matchingPlate.now
  actual := 0

/-- Alone, their naming the plate tells you nothing about whether they're honest this time: it was 1 in 5 and stays
1 in 5. Once it matches the drunk, it's 4 in 5. Their word about the plate was equally strong all along. How often
they're honest was already counted in it. -/
theorem match_shows_honesty_not_strength : ¬ MoreLikelyThanBefore (honestThisTime false) ∧
    MoreLikelyThanBefore (honestThisTime true) ∧ MoreLikelyThanNot (honestThisTime true) ∧
    AddsItsFullWeight matchingPlate := by
  refine ⟨?_, ?_, ?_, teenager_is_as_strong⟩ <;> (first | unfold MoreLikelyThanBefore | unfold MoreLikelyThanNot) <;>
    decide +kernel

/-! ## Barely a reason -/

/-- A chatbot saying it's sure is some reason, and doesn't multiply the odds by even 1.06. The teenager and the
laboratory each multiply them by more than 3.99. -/
theorem barely_a_reason : MoreLikelyThanBefore sureOfItself ∧ ¬ MultipliesTheOddsByMoreThan 106 sureOfItself ∧
    MultipliesTheOddsByMoreThan 399 matchingPlate ∧ MultipliesTheOddsByMoreThan 399 twoLaboratories := by
  unfold MoreLikelyThanBefore MultipliesTheOddsByMoreThan
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"They both said the same thing, so the second counts for more\""
  area := `Areas.evidence
  partOf := some `Believing.SecondOpinion.record
  question := "A drunk witness and then a teenager who makes things up name the same number plate. Does the teenager count for more because it matches?"
  says := "Alone the teenager would be worth nearly nothing. Naming the same plate makes their word worth much more."
  steps := [
    { verdict := .splits, by_ := ``neither_idea_gives_both,
      says := "\"Counts for more\" is two ideas: how strongly it points to the claim, and how far it moves you." },
    { verdict := .follows, by_ := ``teenager_moves_you_more,
      says := "The teenager moves you further after the drunk than alone: from even to 4 in 5, and not from 1 in 17 to 1 in 5." },
    { verdict := .fails, by_ := ``teenager_is_as_strong,
      says := "But their word isn't stronger for matching. Nothing links the two but the truth, so it points to that plate just as strongly alone." },
    { verdict := .follows, by_ := ``Phrases.equally_strong_moves_you_more_iff,
      says := "What decides how far you move is where you start. A second voice as strong as the first moves you more than it would alone exactly when the first left you still doubting." },
    { verdict := .follows, by_ := ``it_depends_where_you_start,
      says := "So the same second blood test moves you less than it would alone if the condition is common, and more if it's rare. It's just as good a test either way." },
    { verdict := .splits, by_ := ``match_shows_honesty_not_strength,
      says := "The match does show the teenager was probably honest this time: 1 in 5 becomes 4 in 5. That's a reason to trust what they say next, and doesn't make this any stronger." },
    { verdict := .splits, by_ := ``barely_a_reason,
      says := "\"A reason\" is two ideas as well: any gain at all, and one worth mentioning. A chatbot that says it's sure, as it nearly always would, gives you only the first." }]
  opponent := "Real witnesses are linked by more than the truth. On a clear night both see well and in fog neither does, so a match also tells you the night was clear, and then their word is stronger than it was alone."
  endings := [
    .proved "If nothing links two witnesses but the truth, the second is as strong as they'd be alone, and how far they move you turns on where you start and how strong they are.",
    .proved "The opponent is right when something else links them: `SecondOpinion.shared_misses_count_for_more` is a case like that.",
    .value "How strong does a reason have to be to be worth mentioning? The clear cases rule out a line below 1.06 times the odds or above 3.99, and leave the rest open.",
    .meaning "Should \"worth mentioning\" go by strength or by movement? The library goes by strength, so strong evidence for something wildly unlikely counts, though it leaves you still disbelieving.",
    .model "Trusting someone more about the next thing because they were right about this one isn't followed any further."]
  adds := [`Phrases.MultipliesTheOddsByMoreThan, `Phrases.MovesYouMoreThanAlone, `Phrases.MovesYouLessThanAlone,
    `Cases.matchingPlate, `Cases.twoLaboratories, `Cases.twoLaboratoriesRare, `Cases.sureOfItself, `Evidence.SureOfItself,
    `Evidence.WitnessWorthMentioning, `Evidence.MatchingPlate, `Evidence.SecondLaboratory, `Evidence.SecondLaboratoryRare,
    `Evidence.WorthMentioningIsSomeReason, `Evidence.AnyGainIsWorthMentioning, `Evidence.SameTeacherWorthMentioning]
  stage := .challenged

end Believing.StrengthOrMovement

import Arguments.Areas.Evidence.Enough.Claims
import Arguments.Areas.Power.Claims
import Arguments.Core.Record

/-! "Ten people told me the same thing, so there must be something in it."

Is that ten reasons to believe it, or one? -/

namespace Believing
open Phrases Cases Evidence

/-! ## When ten is one -/

/-- If you're right about them, and they'd each answer whatever the first person answers, true or not, then
hearing any number of them is no more reason than hearing the first. -/
theorem any_number_of_repeats {n ways : Nat} (s : Settings) (h : Hearing (n + 1) ways) (r : h.seems = h.says)
    (first : h.before 0 = some .saysSo) (same : ∀ p, h.now p = none ∨ h.now p = some .saysSo)
    (repeats : ∀ p w, h.says p w = h.says 0 w) : ¬ (moreReasons s).moreReason h := by
  refine bound s h r ?_
  rintro ⟨w, hb, hn⟩
  have z : h.says 0 w = .saysSo := by
    have := List.all_eq_true.mp hb 0 (List.mem_finRange _)
    simpa [first] using this
  have : fits h.says h.now w = true := List.all_eq_true.mpr fun p _ => by
    rcases same p with e | e <;> simp [e, repeats p w, z]
  rw [this] at hn; exact absurd hn (by decide)

/-- They needn't have copied anyone. Two witnesses who never met, always answer, and would make just the
same mistakes are the same case as one repeating the other: only what they would say comes into it. -/
theorem same_mistakes_are_copies {ways : Nat} (s : Settings) (h : Hearing 2 ways) (r : h.seems = h.says)
    (first : h.before 0 = some .saysSo) (same : ∀ p, h.now p = none ∨ h.now p = some .saysSo)
    (wrong : Fin ways → Bool) (sameMistakes : ∀ p w, h.says p w = yesOrNo (wrong w != h.isSo w)) :
    ¬ (moreReasons s).moreReason h :=
  any_number_of_repeats s h r first same fun p w => by rw [sameMistakes p, sameMistakes 0]

/-! ## Agreement isn't always a good sign -/

/-- Two suspects are asked whether they were together that night. The model has no details, only yes and no.
Each alone would be some reason to believe it. If it's true, each speaks up only some of the time, and not
always the same times. If it's false, they both speak up whenever either does, as people who'd agreed a story
beforehand would. -/
def matchingStories (first both : Bool) : Hearing 2 12 where
  isSo w := w.val < 6
  says p w := if (if p = 0 then w.val < 4 || (6 ≤ w.val && w.val < 9) else 2 ≤ w.val && w.val < 9)
    then .saysSo else .saysNothing
  before p := if both && p == 0 then some .saysSo else none
  now p := if (if both then p == 1 else (p == 0) == first) then some .saysSo else none
  actual := 7

/-- Each is a reason alone. Hearing the second after the first leaves it less likely than not, when it was
likelier than not before. The second is news, and they aren't independent. -/
theorem agreeing_can_count_against :
    MoreLikelyThanBefore (matchingStories true false) ∧ MoreLikelyThanBefore (matchingStories false false) ∧
    MoreLikelyThanNot (matchingStories true false) ∧ ¬ MoreLikelyThanNot (matchingStories true true) ∧
    MightNotHaveHeardIt (matchingStories true true) ∧ ¬ OnlyTheTruthLinksThem (matchingStories true true) := by
  unfold MoreLikelyThanBefore MoreLikelyThanNot OnlyTheTruthLinksThem
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨0, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-! ## When someone else decides what they say

Ask the slave of a kind owner whether they're content. What gets said is a `Situation` like any other:
person 0 has power over it or doesn't, and person 1 is the one speaking. -/

/-- Person 1 is asked whether they're content. `rule` is what gets said, given what each of the two wants
said. `ownerWants` and `theyWant` are what they'd want said if person 1 were content, and if not. -/
def askThem (rule : Wants 2 Unit → Unit → Bool) (ownerWants theyWant : (content : Bool) → Bool) : Hearing 1 2 where
  isSo w := w == 0
  says _ w := yesOrNo (rule (fun p _ => if p = 0 then ownerWants (w == 0) else theyWant (w == 0)) ())
  now _ := some .saysSo
  actual := 0

/-- What gets said is up to the speaker, whatever anyone else wants. The library's own phrase for power. -/
def TheirWordsAreTheirOwn (rule : Wants 2 Unit → Unit → Bool) : Prop :=
  NobodyCouldInterfere ⟨rule, fun _ _ => true, 1, fun _ => Whose.mine⟩

/-- If the owner decides what's said, and wants "content" said either way, hearing it is no reason to
believe it, even when it's true and even if the speaker is honest. -/
theorem their_owners_voice (theyWant : Bool → Bool) :
    ¬ MoreLikelyThanBefore (askThem (fun w i => w 0 i) (fun _ => true) theyWant) :=
  bound_to_say_it _ fun ⟨_, _, hn⟩ => by simp [fits, askThem, yesOrNo] at hn

/-- If their words are their own, and they want to say how it really is, it's a reason. -/
theorem free_and_honest (rule : Wants 2 Unit → Unit → Bool) (ownerWants : Bool → Bool)
    (own : TheirWordsAreTheirOwn rule) : MoreLikelyThanBefore (askThem rule ownerWants id) := by
  have same : askThem rule ownerWants id = askThem (fun w i => w 1 i) id id := by
    unfold askThem; congr 1 <;> · funext _ w; exact congrArg yesOrNo (own _ () rfl)
  rw [same]; unfold MoreLikelyThanBefore; decide +kernel

/-- Being free to speak isn't enough: someone whose words are their own may say they're content either way. -/
theorem free_isnt_enough : TheirWordsAreTheirOwn (fun w i => w 1 i) ∧
    ¬ MoreLikelyThanBefore (askThem (fun w i => w 1 i) id (fun _ => true)) :=
  ⟨fun _ _ _ => rfl, by unfold MoreLikelyThanBefore; decide +kernel⟩

/-- And it isn't needed: an owner who decides what's said, and wants the truth said, leaves it a reason. -/
theorem free_isnt_needed : ¬ TheirWordsAreTheirOwn (fun w i => w 0 i) ∧
    MoreLikelyThanBefore (askThem (fun w i => w 0 i) id (fun _ => true)) :=
  ⟨fun f => absurd (f (fun p _ => p == 0) () rfl) (by decide), by unfold MoreLikelyThanBefore; decide +kernel⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"Ten people told me the same thing\""
  area := `Areas.evidence
  question := "When does one more person saying it give you more reason to believe it?"
  says := "Many people say it, so it's more likely to be true than if one did."
  steps := [
    { verdict := .follows, by_ := ``Evidence.second,
      says := "A second witness who saw it for themselves is more reason than one." },
    { verdict := .fails, by_ := ``Evidence.every_voice_adds_counts_the_rumor,
      says := "But not every voice adds something. Nine people who'd repeat whatever they were told add nothing." },
    { verdict := .follows, by_ := ``Evidence.bound_to_say_it,
      says := "A repeated rumor and a stopped clock fail for one reason: given what you'd already heard, you were bound to hear it." },
    { verdict := .follows, by_ := ``same_mistakes_are_copies,
      says := "They needn't have copied each other. Two people who'd make the same mistakes count once." },
    { verdict := .follows, by_ := ``Evidence.repeater,
      says := "Someone whose answer depends only on what the first person said adds nothing." },
    { verdict := .splits, by_ := ``Evidence.choosing_whom_to_follow_can_add,
      says := "Following is two things. A follower who'd repeat anyone adds nothing. One who only follows good sources adds something: that they follow this one tells you it's good." },
    { verdict := .splits, by_ := ``agreeing_can_count_against,
      says := "Agreeing isn't the same as adding support. Two stories can each be a reason and be less of one together." },
    { verdict := .fails, by_ := ``Evidence.never_wrong_silences_every_witness,
      says := "They needn't be someone who'd never say it falsely. No real witness passes that." },
    { verdict := .splits, by_ := ``Evidence.rare,
      says := "\"A reason to believe it\" is two ideas: more reason than you had, and enough." },
    { verdict := .fails, by_ := ``Evidence.only_the_yeses_forgets_who_denied_it,
      says := "Ten out of how many? Counting only those who say so forgets everyone who denied it." },
    { verdict := .fails, by_ := ``their_owners_voice,
      says := "If someone else decides what a person says, and wants it said either way, hearing it is no reason to believe it, even when it's true." },
    { verdict := .splits, by_ := ``free_isnt_enough,
      says := "Being free to speak and being worth believing are two things. A proud person may say they're content either way." },
    { verdict := .undecided, by_ := ``Evidence.one_ruling_settles_both,
      says := "Does a reason go by what people are really like, or by what you can tell? A good thermometer you've never tested and a copy you can't detect turn on the same answer, in opposite ways." }]
  opponent := "You never know what people would have said, so this can't be used. In life you go by who has been right before, and by how many agree."
  endings := [
    .fact "Would these people make the same mistakes? You'd have to see them be wrong.",
    .value "How sure do you have to be? It may depend on what happens if you're wrong.",
    .meaning "Is a good source a reason if you've no way to tell it's good?",
    .model "Where your idea of what someone would say comes from. The model hands it to you.",
    .model "Someone who chooses what to tell you, and leaves the rest out."]
  adds := [`Phrases.MoreLikelyThanBefore, `Phrases.SeemsMoreLikelyThanBefore, `Phrases.MoreLikelyThanNot,
    `Phrases.TimesLikelierThanNot, `Phrases.RightThisTime, `Phrases.UsuallyRight, `Phrases.NeverSaysItFalsely,
    `Phrases.MightNotHaveHeardIt, `Phrases.OnlyTheTruthLinksThem, `Cases.carefulRepeater, `Cases.oneAgainstTwo,
    `Cases.freeButProud, `Cases.hiddenCopy, `Cases.followerWhoChoosesWell, `Evidence.FollowerWhoChoosesWell,
    `Evidence.MereRepeaterAddsNothing, `Evidence.NeverUnlessTheFirstDoesAddsNothing, `Evidence.CarefulRepeater, `Evidence.OneAgainstTwo, `Evidence.FreeButProud,
    `Evidence.HiddenCopy, `Evidence.OnlyCountTheYeses, `Cases.stoppedClock, `Cases.alwaysSaysYoureWell, `Cases.fallibleWitness,
    `Cases.knownLiar, `Cases.nineRepeatIt, `Cases.secondWitness, `Cases.rareIllnessTest, `Cases.untriedThermometer,
    `Evidence.StoppedClock, `Evidence.TestThatSaysYoureWell, `Evidence.FallibleWitness, `Evidence.KnownLiar,
    `Evidence.NineRepeatIt, `Evidence.SecondWitness, `Evidence.RareIllness, `Evidence.BoundToSayItNoReason,
    `Evidence.BeingRightIsAReason, `Evidence.UsuallyRightIsAReason, `Evidence.OnlyTheNeverWrong,
    `Evidence.EveryVoiceAdds, `Evidence.UntriedThermometer, `Evidence.OneWitnessIsEnough]
  stage := .challenged

end Believing

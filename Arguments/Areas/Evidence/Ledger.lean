import Arguments.Areas.Evidence.Hearing
import Arguments.Core.Settings

/-! What the library holds about being told things, all true together. Two things are in dispute, each with
its own open questions, and one claim is about both. -/

/-- What's in dispute: when what you hear gives you more reason to believe it. -/
structure Evidence.MoreReason where
  /-- What you hear gives you more reason to believe it than you had. -/
  moreReason : {people ways : Nat} → Hearing people ways → Prop

/-- What's in dispute: when you have enough reason to believe it. -/
structure Evidence.EnoughReason where
  /-- After hearing it, you have enough reason to believe it. -/
  enoughReason : {people ways : Nat} → Hearing people ways → Prop

namespace Evidence
open Phrases Cases

/-- A stopped clock gives no reason, even when it's right. -/
@[claim] def StoppedClock (e : MoreReason) : Prop := ¬ e.moreReason stoppedClock
/-- A test that tells everyone they're well gives no reason, though it's nearly always right. -/
@[claim] def TestThatSaysYoureWell (e : MoreReason) : Prop := ¬ e.moreReason alwaysSaysYoureWell
/-- Someone who's sometimes wrong can still give you a reason. -/
@[claim] def FallibleWitness (e : MoreReason) : Prop := e.moreReason fallibleWitness
/-- A known liar's word is no reason to believe what they say. -/
@[claim] def KnownLiar (e : MoreReason) : Prop := ¬ e.moreReason knownLiar
/-- Nine people who'd repeat whatever the witness said add nothing to it. -/
@[claim] def NineRepeatIt (e : MoreReason) : Prop := ¬ e.moreReason nineRepeatIt
/-- Someone who passes on what they heard, but not when it strikes them as false, adds something. -/
@[claim] def CarefulRepeater (e : MoreReason) : Prop := e.moreReason carefulRepeater
/-- One witness saying so is no reason when two just as good deny it. -/
@[claim] def OneAgainstTwo (e : MoreReason) : Prop := ¬ e.moreReason oneAgainstTwo
/-- Someone who'd say they were content either way gives no reason, however free they are. -/
@[claim] def FreeButProud (e : MoreReason) : Prop := ¬ e.moreReason freeButProud
/-- A second witness who saw it for themselves adds something. -/
@[claim] def SecondWitness (e : MoreReason) : Prop := e.moreReason secondWitness
/-- A positive test for a rare illness is a reason, and not enough of one. -/
@[claim] def RareIllness (m : MoreReason) (e : EnoughReason) : Prop :=
  m.moreReason rareIllnessTest ∧ ¬ e.enoughReason rareIllnessTest

/-- If you're right about what they'd say, and they were bound to say it given what you'd already heard,
it's no more reason than you had. -/
@[claim] def BoundToSayItNoReason (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), h.seems = h.says → ¬ MightNotHaveHeardIt h → ¬ e.moreReason h

/-! ## Turned away -/

/-- If what they say is true, it was a reason to believe it. -/
@[contested] def BeingRightIsAReason (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), RightThisTime h → e.moreReason h

@[clash] theorem right_trusts_the_stopped_clock (e : MoreReason) (right : BeingRightIsAReason e)
    (clock : StoppedClock e) : False := clock (right stoppedClock rfl)

/-- If they're usually right, what they say is a reason. -/
@[contested] def UsuallyRightIsAReason (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), UsuallyRight h → e.moreReason h

@[clash] theorem usually_right_trusts_the_useless_test (e : MoreReason) (usually : UsuallyRightIsAReason e)
    (test : TestThatSaysYoureWell e) : False :=
  test (usually alwaysSaysYoureWell (by unfold UsuallyRight; decide +kernel))

/-- Only someone who'd never say it falsely gives you a reason. -/
@[contested] def OnlyTheNeverWrong (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), e.moreReason h → NeverSaysItFalsely h

@[clash] theorem never_wrong_silences_every_witness (e : MoreReason) (never : OnlyTheNeverWrong e)
    (witness : FallibleWitness e) : False :=
  absurd (never fallibleWitness witness) (by unfold NeverSaysItFalsely; decide +kernel)

/-- Whoever else says it too, that's more reason. -/
@[contested] def EveryVoiceAdds (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), (∃ p, h.now p = some .saysSo ∧ h.before p = none) →
    (∀ p, h.now p ≠ some .deniesIt) → e.moreReason h

@[clash] theorem every_voice_adds_counts_the_rumor (e : MoreReason) (every : EveryVoiceAdds e)
    (rumor : NineRepeatIt e) : False := rumor (every nineRepeatIt ⟨1, by decide, by decide⟩ (by decide))

/-- If anyone says so, that's a reason, whoever denies it. -/
@[contested] def OnlyCountTheYeses (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), (∃ p, h.now p = some .saysSo) → e.moreReason h

@[clash] theorem only_the_yeses_forgets_who_denied_it (e : MoreReason) (yeses : OnlyCountTheYeses e)
    (two : OneAgainstTwo e) : False := two (yeses oneAgainstTwo ⟨0, by decide⟩)

/-! ## Open -/

/-- OPEN: is a reading a reason, from a thermometer that works when for all you know it's stuck? -/
@[open_question] def UntriedThermometer (e : MoreReason) : Prop := e.moreReason untriedThermometer

/-- OPEN: does a second witness give you more reason, if they only copied the first and you can't tell? -/
@[open_question] def HiddenCopy (e : MoreReason) : Prop := e.moreReason hiddenCopy

/-- OPEN: is one witness who's right four times in five enough to believe it? -/
@[open_question] def OneWitnessIsEnough (e : EnoughReason) : Prop := e.enoughReason fallibleWitness

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- Whether a reason goes by what you can tell about them, or by what they're really like. -/
@[knob] def goesByWhatYouCanTell : Knob := ⟨decl_name%⟩
/-- Whether being believed takes more than being likelier than not. -/
@[knob] def strict : Knob := ⟨decl_name%⟩

@[meaning] def moreReasons (s : Settings) : MoreReason where
  moreReason h := if s.yes goesByWhatYouCanTell then SeemsMoreLikelyThanBefore h else MoreLikelyThanBefore h

@[meaning] def enoughReasons (s : Settings) : EnoughReason where
  enoughReason h := TimesLikelierThanNot (if s.yes strict then 9 else 1) h

instance {p w : Nat} (h : Hearing p w) (s : Fin p → Fin w → Answer) : Decidable (raisesTheOdds h s) := by
  unfold raisesTheOdds; infer_instance

/-- When you're right about them, the first question makes no difference. -/
theorem when_youre_right_about_them (s : Settings) {p w : Nat} (h : Hearing p w) (r : h.seems = h.says) :
    (moreReasons s).moreReason h ↔ MoreLikelyThanBefore h := by
  show (if s.yes goesByWhatYouCanTell then raisesTheOdds h h.seems else raisesTheOdds h h.says) ↔
    raisesTheOdds h h.says
  rw [r]; simp

/-- If you were bound to hear it, given what you'd heard, it doesn't change the odds. A stopped clock and a
repeated rumor fail for this one reason. -/
theorem bound_to_say_it {p w : Nat} (h : Hearing p w) (bound : ¬ MightNotHaveHeardIt h) :
    ¬ MoreLikelyThanBefore h := by
  have same : (fun v => fits h.says h.before v && fits h.says h.now v) = fits h.says h.before := by
    funext v
    cases hb : fits h.says h.before v
    · rfl
    · cases hn : fits h.says h.now v
      · exact absurd ⟨v, hb, hn⟩ bound
      · rfl
  have each : ∀ so, fitAfter h h.says so = fitBefore h h.says so := fun so => by
    unfold fitAfter fitBefore; congr 1; funext v; exact congrArg (h.isSo v == so && ·) (congrFun same v)
  unfold MoreLikelyThanBefore raisesTheOdds
  rw [each, each, Nat.mul_comm]; exact Nat.lt_irrefl _

theorem bound (s : Settings) : BoundToSayItNoReason (moreReasons s) := fun h r b m =>
  bound_to_say_it h b ((when_youre_right_about_them s h r).mp m)

theorem clock (s : Settings) : StoppedClock (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem well (s : Settings) : TestThatSaysYoureWell (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem witness (s : Settings) : FallibleWitness (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem liar (s : Settings) : KnownLiar (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem rumor (s : Settings) : NineRepeatIt (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem second (s : Settings) : SecondWitness (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem careful (s : Settings) : CarefulRepeater (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem outnumbered (s : Settings) : OneAgainstTwo (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem proud (s : Settings) : FreeButProud (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem rare (s : Settings) : RareIllness (moreReasons s) (enoughReasons s) :=
  ⟨(when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel), by
    show ¬ TimesLikelierThanNot (if s.yes strict then 9 else 1) rareIllnessTest
    cases s.yes strict
    · show ¬ 1 * _ < _; decide +kernel
    · show ¬ 9 * _ < _; decide +kernel⟩

theorem untried_open : (∃ s, UntriedThermometer (moreReasons s)) ∧ ∃ s, ¬ UntriedThermometer (moreReasons s) :=
  ⟨⟨Settings.none, show raisesTheOdds untriedThermometer untriedThermometer.says by decide +kernel⟩,
   ⟨Settings.none.set goesByWhatYouCanTell 1, show ¬ raisesTheOdds untriedThermometer untriedThermometer.seems by decide +kernel⟩⟩

theorem copy_open : (∃ s, HiddenCopy (moreReasons s)) ∧ ∃ s, ¬ HiddenCopy (moreReasons s) :=
  ⟨⟨Settings.none.set goesByWhatYouCanTell 1, show raisesTheOdds hiddenCopy hiddenCopy.seems by decide +kernel⟩,
   ⟨Settings.none, show ¬ raisesTheOdds hiddenCopy hiddenCopy.says by decide +kernel⟩⟩

/-- The thermometer and the hidden copy are one question, and it answers them opposite ways: here, whoever
trusts the untried thermometer has to say the hidden copy gave you nothing. -/
theorem one_ruling_settles_both (s : Settings) : UntriedThermometer (moreReasons s) ↔ ¬ HiddenCopy (moreReasons s) := by
  show (if s.yes goesByWhatYouCanTell then _ else _) ↔ ¬ (if s.yes goesByWhatYouCanTell then _ else _)
  cases s.yes goesByWhatYouCanTell
  · exact iff_of_true (show raisesTheOdds untriedThermometer untriedThermometer.says by decide +kernel)
      (show ¬ raisesTheOdds hiddenCopy hiddenCopy.says by decide +kernel)
  · exact iff_of_false (show ¬ raisesTheOdds untriedThermometer untriedThermometer.seems by decide +kernel)
      (fun n => n (show raisesTheOdds hiddenCopy hiddenCopy.seems by decide +kernel))

theorem enough_open : (∃ s, OneWitnessIsEnough (enoughReasons s)) ∧ ∃ s, ¬ OneWitnessIsEnough (enoughReasons s) :=
  ⟨⟨Settings.none, show 1 * fitAfter fallibleWitness fallibleWitness.says false <
      fitAfter fallibleWitness fallibleWitness.says true by decide +kernel⟩,
   ⟨Settings.none.set strict 1, show ¬ 9 * fitAfter fallibleWitness fallibleWitness.says false <
      fitAfter fallibleWitness fallibleWitness.says true by decide +kernel⟩⟩

end Evidence

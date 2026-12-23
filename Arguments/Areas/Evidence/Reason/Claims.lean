import Arguments.Areas.Evidence.Reason.Phrases
import Arguments.Core.Settings

/-! What the library holds about when what you hear gives you more reason to believe it. How much reason is
enough is in `Enough/`. -/

/-- What's in dispute: when what you hear gives you more reason to believe it. -/
structure Evidence.MoreReason where
  /-- What you hear gives you more reason to believe it than you had. -/
  moreReason : {people ways : Nat} → Hearing people ways → Prop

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
/-- Two students of one teacher, who share some of their mistakes, still add something. -/
@[claim] def SameTeacher (e : MoreReason) : Prop := e.moreReason sameTeacher
/-- Two who were taught to miss the same things, and not to see the same things that aren't there, still add something. -/
@[claim] def SharedBlindSpot (e : MoreReason) : Prop := e.moreReason sharedBlindSpot
/-- Someone who only repeats a source, and is good at choosing which sources to repeat, adds something. -/
@[claim] def FollowerWhoChoosesWell (e : MoreReason) : Prop := e.moreReason followerWhoChoosesWell
/-- Someone who passes on what they heard, but not when it strikes them as false, adds something. -/
@[claim] def CarefulRepeater (e : MoreReason) : Prop := e.moreReason carefulRepeater
/-- One witness saying so is no reason when two just as good deny it. -/
@[claim] def OneAgainstTwo (e : MoreReason) : Prop := ¬ e.moreReason oneAgainstTwo
/-- Someone who'd say they were content either way gives no reason, however free they are. -/
@[claim] def FreeButProud (e : MoreReason) : Prop := ¬ e.moreReason freeButProud
/-- A second witness who saw it for themselves adds something. -/
@[claim] def SecondWitness (e : MoreReason) : Prop := e.moreReason secondWitness
/-- If you're right about what they'd say, and they were bound to say it given what you'd already heard,
it's no more reason than you had. -/
@[claim] def BoundToSayItNoReason (e : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), h.seems = h.says → ¬ MightNotHaveHeardIt h → ¬ e.moreReason h

/-- If what someone answers depends only on what the first person answered, and you know that, they add nothing.
Alvin Goldman ("Experts: Which Ones Should You Trust?", 2001) says this of a follower who believes whatever their
guru does. David Coady ("When Experts Disagree", 2006) replies that whom someone chose to follow can tell you
something. Both fit here: a follower who chooses is answering to more than what the guru said. (Goldman from
summaries and Coady from the abstract and summaries, not the full texts.) -/
@[claim] def MereRepeaterAddsNothing (e : MoreReason) : Prop :=
  ∀ {ways : Nat} (h : Hearing 2 ways), h.seems = h.says → (h.before 0).isSome = true → h.before 1 = none →
    h.now 0 = none → (∃ f : Answer → Answer, ∀ w, h.says 1 w = f (h.says 0 w)) → ¬ e.moreReason h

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

/-- Someone who never says it unless the first person does adds nothing. It sounds like the claim that a mere
follower adds nothing, and covers more: they may have been careful about when to follow, or have looked for
themselves. -/
@[contested] def NeverUnlessTheFirstDoesAddsNothing (e : MoreReason) : Prop :=
  ∀ {ways : Nat} (h : Hearing 2 ways), h.before 0 = some .saysSo → h.now 0 = none → h.now 1 = some .saysSo →
    (∀ w, h.says 1 w = .saysSo → h.says 0 w = .saysSo) → ¬ e.moreReason h

@[clash] theorem choosing_whom_to_follow_can_add (e : MoreReason) (nothing : NeverUnlessTheFirstDoesAddsNothing e)
    (chooses : FollowerWhoChoosesWell e) : False :=
  nothing followerWhoChoosesWell rfl rfl rfl (by decide +kernel) chooses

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

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- Whether a reason goes by what you can tell about them, or by what they're really like. -/
@[knob] def goesByWhatYouCanTell : Knob := ⟨decl_name%⟩

@[meaning] def moreReasons (s : Settings) : MoreReason where
  moreReason h := if s.yes goesByWhatYouCanTell then SeemsMoreLikelyThanBefore h else MoreLikelyThanBefore h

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

theorem repeater (s : Settings) : MereRepeaterAddsNothing (moreReasons s) := by
  intro ways h r first quiet still ⟨f, only⟩ m
  have m := (when_youre_right_about_them s h r).mp m
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp first
  have b : ∀ w, fits h.says h.before w = (h.says 0 w == a) := fun w => by
    simp [fits, List.finRange_succ, ha, quiet]
  have said : ∀ w, fits h.says h.before w = true → h.says 1 w = f a := fun w hw => by
    rw [b w] at hw; rw [only w, eq_of_beq hw]
  by_cases fit : ∀ c, h.now 1 = some c → f a = c
  · refine bound_to_say_it h (fun ⟨w, hb, hn⟩ => ?_) m
    have : fits h.says h.now w = true := by
      cases e : h.now 1 with
      | none => simp [fits, List.finRange_succ, still, e]
      | some c => simp [fits, List.finRange_succ, still, e, said w hb, fit c e]
    rw [this] at hn; exact absurd hn (by decide)
  · obtain ⟨c, hc⟩ := Classical.not_forall.mp fit
    obtain ⟨e, ne⟩ := Classical.not_imp.mp hc
    have never : fitAfter h h.says true = 0 := by
      unfold fitAfter count
      refine List.countP_eq_zero.mpr fun w _ hw => ?_
      simp only [Bool.and_eq_true] at hw
      have := hw.2.2
      simp [fits, List.finRange_succ, still, e, said w hw.2.1] at this
      exact ne this
    unfold MoreLikelyThanBefore raisesTheOdds at m
    rw [never] at m; omega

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
theorem teacher (s : Settings) : SameTeacher (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem blind_spot (s : Settings) : SharedBlindSpot (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem follower (s : Settings) : FollowerWhoChoosesWell (moreReasons s) :=
  (when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel)
theorem outnumbered (s : Settings) : OneAgainstTwo (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
theorem proud (s : Settings) : FreeButProud (moreReasons s) := fun m =>
  absurd ((when_youre_right_about_them s _ rfl).mp m) (by unfold MoreLikelyThanBefore; decide +kernel)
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

end Evidence

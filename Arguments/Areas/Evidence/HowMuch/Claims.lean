import Arguments.Areas.Evidence.HowMuch.Phrases
import Arguments.Areas.Evidence.Reason.Claims

/-! What the library holds about when a reason is strong enough to be worth mentioning. `Reason/` is about any gain
at all, however tiny. -/

/-- What's in dispute: when what you hear is a reason worth mentioning. -/
structure Evidence.NoticeableReason where
  /-- What you hear is strong enough to be worth mentioning as a reason. -/
  noticeableReason : {people ways : Nat} → Hearing people ways → Prop

namespace Evidence
open Phrases Cases

/-- A chatbot saying it's sure, as it nearly always would, isn't worth mentioning. -/
@[claim] def SureOfItself (e : NoticeableReason) : Prop := ¬ e.noticeableReason sureOfItself
/-- A witness who's right four times in five is. -/
@[claim] def WitnessWorthMentioning (e : NoticeableReason) : Prop := e.noticeableReason fallibleWitness
/-- So is the teenager who names the same plate. -/
@[claim] def MatchingPlate (e : NoticeableReason) : Prop := e.noticeableReason matchingPlate
/-- And the second laboratory. -/
@[claim] def SecondLaboratory (e : NoticeableReason) : Prop := e.noticeableReason twoLaboratories

/-- And the second laboratory when the condition is rare. -/
@[claim] def SecondLaboratoryRare (e : NoticeableReason) : Prop := e.noticeableReason twoLaboratoriesRare

/-- Whatever's worth mentioning is at least some reason. -/
@[claim] def WorthMentioningIsSomeReason (e : NoticeableReason) (m : MoreReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), e.noticeableReason h → m.moreReason h

/-- Any gain at all, however tiny, is worth mentioning. -/
@[contested] def AnyGainIsWorthMentioning (e : NoticeableReason) : Prop :=
  ∀ {people ways : Nat} (h : Hearing people ways), h.seems = h.says → MoreLikelyThanBefore h → e.noticeableReason h

@[clash] theorem any_gain_counts_the_chatbot (e : NoticeableReason) (any : AnyGainIsWorthMentioning e)
    (sure : SureOfItself e) : False :=
  sure (any sureOfItself rfl (by unfold MoreLikelyThanBefore; decide +kernel))

/-- OPEN: is a second student of the same teacher worth mentioning, once you've heard the first? -/
@[open_question] def SameTeacherWorthMentioning (e : NoticeableReason) : Prop := e.noticeableReason sameTeacher

/-- How strong a reason has to be to be worth mentioning. The clear cases rule out a line below 1.06 times the odds,
where the chatbot would count, and above 3.99, where the witness wouldn't. Where it falls between is open. (Kass and
Raftery, "Bayes Factors", 1995, section 3.2, call anything up to 3.2 "not worth more than a bare mention".) -/
@[knob] def howStrong : Knob := ⟨decl_name%⟩

/-- The least that's worth mentioning, in percent. -/
def worthMentioning (s : Settings) : Nat := s.between howStrong 106 399

@[meaning] def noticeableReasons (s : Settings) : NoticeableReason where
  noticeableReason h := strongerThan (worthMentioning s) h (if s.yes goesByWhatYouCanTell then h.seems else h.says)

instance {p w : Nat} (t : Nat) (h : Hearing p w) (says : Fin p → Fin w → Answer) : Decidable (strongerThan t h says) := by
  unfold strongerThan; infer_instance

/-- When you're right about them, it goes by what they really would have said. -/
theorem worth_mentioning_iff (s : Settings) {p w : Nat} (h : Hearing p w) (r : h.seems = h.says) :
    (noticeableReasons s).noticeableReason h ↔ strongerThan (worthMentioning s) h h.says := by
  show strongerThan _ h (if s.yes goesByWhatYouCanTell then h.seems else h.says) ↔ _
  rw [r]; simp

/-- What's stronger than more is stronger than less. -/
theorem stronger_than_less {p w t u : Nat} {h : Hearing p w} {says : Fin p → Fin w → Answer} (le : t ≤ u)
    (strong : strongerThan u h says) : strongerThan t h says :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) strong

/-- Anything stronger than 3.99 times is worth mentioning, wherever the line falls. -/
theorem strong_enough (s : Settings) {p w : Nat} {h : Hearing p w} (r : h.seems = h.says)
    (strong : strongerThan 399 h h.says) : (noticeableReasons s).noticeableReason h :=
  (worth_mentioning_iff s h r).mpr (stronger_than_less (s.between_le_high howStrong (by decide)) strong)

theorem sure_of_itself (s : Settings) : SureOfItself (noticeableReasons s) := fun n =>
  absurd (stronger_than_less (s.low_le_between howStrong 106 399) ((worth_mentioning_iff s _ rfl).mp n))
    (by decide +kernel)
theorem witness_worth_mentioning (s : Settings) : WitnessWorthMentioning (noticeableReasons s) :=
  strong_enough s rfl (by decide +kernel)
theorem matching_plate (s : Settings) : MatchingPlate (noticeableReasons s) := strong_enough s rfl (by decide +kernel)
theorem second_laboratory (s : Settings) : SecondLaboratory (noticeableReasons s) :=
  strong_enough s rfl (by decide +kernel)

theorem second_laboratory_rare (s : Settings) : SecondLaboratoryRare (noticeableReasons s) :=
  strong_enough s rfl (by decide +kernel)

theorem some_reason (s : Settings) : WorthMentioningIsSomeReason (noticeableReasons s) (moreReasons s) := by
  intro people ways h n
  have n : strongerThan (worthMentioning s) h (if s.yes goesByWhatYouCanTell then h.seems else h.says) := n
  have any := stronger_than_less (Nat.le_trans (by decide : 100 ≤ 106) (s.low_le_between howStrong 106 399)) n
  show if s.yes goesByWhatYouCanTell then raisesTheOdds h h.seems else raisesTheOdds h h.says
  cases e : s.yes goesByWhatYouCanTell <;>
    · simp only [e] at any
      unfold strongerThan at any
      simp only [Bool.false_eq_true, ite_true, ite_false] at any ⊢
      unfold raisesTheOdds; omega

theorem same_teacher_open : (∃ s, SameTeacherWorthMentioning (noticeableReasons s)) ∧
    ∃ s, ¬ SameTeacherWorthMentioning (noticeableReasons s) :=
  ⟨⟨Settings.none, show strongerThan 106 sameTeacher sameTeacher.says by decide +kernel⟩,
   ⟨Settings.none.set howStrong 293, show ¬ strongerThan 399 sameTeacher sameTeacher.says by decide +kernel⟩⟩

end Evidence

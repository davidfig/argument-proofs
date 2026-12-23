import Arguments.Areas.Evidence.Enough.Phrases
import Arguments.Areas.Evidence.Reason.Claims

/-! What the library holds about when you have enough reason to believe something. One claim is about this and
more reason together. -/

/-- What's in dispute: when you have enough reason to believe it. -/
structure Evidence.EnoughReason where
  /-- After hearing it, you have enough reason to believe it. -/
  enoughReason : {people ways : Nat} → Hearing people ways → Prop

namespace Evidence
open Phrases Cases

/-- A positive test for a rare illness is a reason, and not enough of one. -/
@[claim] def RareIllness (m : MoreReason) (e : EnoughReason) : Prop :=
  m.moreReason rareIllnessTest ∧ ¬ e.enoughReason rareIllnessTest

/-- OPEN: is one witness who's right four times in five enough to believe it? -/
@[open_question] def OneWitnessIsEnough (e : EnoughReason) : Prop := e.enoughReason fallibleWitness

/-- Whether being believed takes more than being likelier than not. -/
@[knob] def strict : Knob := ⟨decl_name%⟩

@[meaning] def enoughReasons (s : Settings) : EnoughReason where
  enoughReason h := TimesLikelierThanNot (if s.yes strict then 9 else 1) h

theorem rare (s : Settings) : RareIllness (moreReasons s) (enoughReasons s) :=
  ⟨(when_youre_right_about_them s _ rfl).mpr (by unfold MoreLikelyThanBefore; decide +kernel), by
    show ¬ TimesLikelierThanNot (if s.yes strict then 9 else 1) rareIllnessTest
    cases s.yes strict
    · show ¬ 1 * _ < _; decide +kernel
    · show ¬ 9 * _ < _; decide +kernel⟩

theorem enough_open : (∃ s, OneWitnessIsEnough (enoughReasons s)) ∧ ∃ s, ¬ OneWitnessIsEnough (enoughReasons s) :=
  ⟨⟨Settings.none, show 1 * fitAfter fallibleWitness fallibleWitness.says false <
      fitAfter fallibleWitness fallibleWitness.says true by decide +kernel⟩,
   ⟨Settings.none.set strict 1, show ¬ 9 * fitAfter fallibleWitness fallibleWitness.says false <
      fitAfter fallibleWitness fallibleWitness.says true by decide +kernel⟩⟩

end Evidence

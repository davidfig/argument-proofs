import Arguments.Areas.Evidence.Enough.Claims
import Arguments.Core.Record

/-! Every phrase about being told things, tried on every case. -/

namespace Evidence
open Phrases Cases

def hearings : List (Lean.Name × (Σ p w, Hearing p w)) := [
  (``stoppedClock, ⟨_, _, stoppedClock⟩), (``alwaysSaysYoureWell, ⟨_, _, alwaysSaysYoureWell⟩),
  (``fallibleWitness, ⟨_, _, fallibleWitness⟩), (``knownLiar, ⟨_, _, knownLiar⟩),
  (``nineRepeatIt, ⟨_, _, nineRepeatIt⟩), (``secondWitness, ⟨_, _, secondWitness⟩), (``sameTeacher, ⟨_, _, sameTeacher⟩), (``sharedBlindSpot, ⟨_, _, sharedBlindSpot⟩),
  (``followerWhoChoosesWell, ⟨_, _, followerWhoChoosesWell⟩),
  (``carefulRepeater, ⟨_, _, carefulRepeater⟩), (``oneAgainstTwo, ⟨_, _, oneAgainstTwo⟩),
  (``freeButProud, ⟨_, _, freeButProud⟩), (``hiddenCopy, ⟨_, _, hiddenCopy⟩),
  (``rareIllnessTest, ⟨_, _, rareIllnessTest⟩), (``untriedThermometer, ⟨_, _, untriedThermometer⟩)]

def tryHearings (P : ∀ {p w : Nat}, Hearing p w → Bool) : List (Option Bool) :=
  hearings.map fun h => some (P h.2.2.2)

def everyPerson {n : Nat} (f : Fin n → Bool) : Bool := (List.finRange n).all f

/-- Each answer is worked out from the phrase itself, so a table can't say what the phrase doesn't. -/
instance {p w : Nat} (h : Hearing p w) : Decidable (MoreLikelyThanBefore h) := by unfold MoreLikelyThanBefore; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (SeemsMoreLikelyThanBefore h) := by unfold SeemsMoreLikelyThanBefore; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MoreLikelyThanNot h) := by unfold MoreLikelyThanNot; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (RightThisTime h) := by unfold RightThisTime; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (UsuallyRight h) := by unfold UsuallyRight; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (NeverSaysItFalsely h) := by unfold NeverSaysItFalsely; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MightNotHaveHeardIt h) := by unfold MightNotHaveHeardIt; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (OnlyTheTruthLinksThem h) := by unfold OnlyTheTruthLinksThem; infer_instance

@[table] def hearingTable : Table where
  cases := hearings.map (·.1)
  rows := [
    (``MoreLikelyThanBefore, tryHearings fun h => decide (MoreLikelyThanBefore h)),
    (``SeemsMoreLikelyThanBefore, tryHearings fun h => decide (SeemsMoreLikelyThanBefore h)),
    (``MoreLikelyThanNot, tryHearings fun h => decide (MoreLikelyThanNot h)),
    (``RightThisTime, tryHearings fun h => decide (RightThisTime h)),
    (``UsuallyRight, tryHearings fun h => decide (UsuallyRight h)),
    (``NeverSaysItFalsely, tryHearings fun h => decide (NeverSaysItFalsely h)),
    (``MightNotHaveHeardIt, tryHearings fun h => decide (MightNotHaveHeardIt h)),
    (``OnlyTheTruthLinksThem, tryHearings fun h => decide (OnlyTheTruthLinksThem h))]

/-- In every case, what you heard is what they'd really have said. -/
theorem every_case_could_happen : (hearings.all fun h =>
    fits h.2.2.2.says h.2.2.2.before h.2.2.2.actual && fits h.2.2.2.says h.2.2.2.now h.2.2.2.actual) = true := by
  decide +kernel

end Evidence

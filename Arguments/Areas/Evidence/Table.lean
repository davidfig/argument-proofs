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

@[table] def hearingTable : Table where
  cases := hearings.map (·.1)
  rows := [
    (``MoreLikelyThanBefore, tryHearings fun h => decide (raisesTheOdds h h.says)),
    (``SeemsMoreLikelyThanBefore, tryHearings fun h => decide (raisesTheOdds h h.seems)),
    (``MoreLikelyThanNot, tryHearings fun h => decide (fitAfter h h.says false < fitAfter h h.says true)),
    (``RightThisTime, tryHearings fun h => h.isSo h.actual),
    (``UsuallyRight, tryHearings fun {_ w} h => everyPerson fun q =>
      !(h.now q).isSome || decide (w < 2 * count fun v => h.says q v == yesOrNo (h.isSo v))),
    (``NeverSaysItFalsely, tryHearings fun h => everyPerson fun q =>
      !(h.now q).isSome || everyPerson fun v => h.isSo v || h.says q v != .saysSo),
    (``MightNotHaveHeardIt, tryHearings fun h => !everyPerson fun v =>
      !fits h.says h.before v || fits h.says h.now v),
    (``OnlyTheTruthLinksThem, tryHearings fun h => [true, false].all fun so =>
      fitAfter h h.says so * (count fun w => h.isSo w == so) ==
        fitBefore h h.says so * (count fun w => h.isSo w == so && fits h.says h.now w))]

/-- In every case, what you heard is what they'd really have said. -/
theorem every_case_could_happen : (hearings.all fun h =>
    fits h.2.2.2.says h.2.2.2.before h.2.2.2.actual && fits h.2.2.2.says h.2.2.2.now h.2.2.2.actual) = true := by
  decide +kernel

end Evidence

import Arguments.Areas.Evidence.HowMuch.Phrases
import Arguments.Core.Record

/-! How much each second voice adds, in every case where you'd already heard someone. -/

namespace Evidence
open Phrases Cases

def seconds : List (Lean.Name × (Σ p w, Hearing p w)) := [
  (``secondWitness, ⟨_, _, secondWitness⟩), (``sameTeacher, ⟨_, _, sameTeacher⟩), (``sharedBlindSpot, ⟨_, _, sharedBlindSpot⟩),
  (``followerWhoChoosesWell, ⟨_, _, followerWhoChoosesWell⟩),
  (``nineRepeatIt, ⟨_, _, nineRepeatIt⟩), (``carefulRepeater, ⟨_, _, carefulRepeater⟩),
  (``hiddenCopy, ⟨_, _, hiddenCopy⟩), (``matchingPlate, ⟨_, _, matchingPlate⟩),
  (``twoLaboratories, ⟨_, _, twoLaboratories⟩), (``twoLaboratoriesRare, ⟨_, _, twoLaboratoriesRare⟩), (``sureOfItself, ⟨_, _, sureOfItself⟩)]

def trySeconds (P : ∀ {p w : Nat}, Hearing p w → Bool) : List (Option Bool) :=
  seconds.map fun h => some (P h.2.2.2)

/-- Each answer is worked out from the phrase itself, so a table can't say what the phrase doesn't. -/
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsItsFullWeight h) := by unfold AddsItsFullWeight; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsLessThanAlone h) := by unfold AddsLessThanAlone; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsMoreThanAlone h) := by unfold AddsMoreThanAlone; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MovesYouMoreThanAlone h) := by unfold MovesYouMoreThanAlone; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MovesYouLessThanAlone h) := by unfold MovesYouLessThanAlone; infer_instance

@[table] def weightTable : Table where
  cases := seconds.map (·.1)
  rows := [
    (``AddsItsFullWeight, trySeconds fun h => decide (AddsItsFullWeight h)),
    (``AddsLessThanAlone, trySeconds fun h => decide (AddsLessThanAlone h)),
    (``AddsMoreThanAlone, trySeconds fun h => decide (AddsMoreThanAlone h)),
    (``MovesYouMoreThanAlone, trySeconds fun h => decide (MovesYouMoreThanAlone h)),
    (``MovesYouLessThanAlone, trySeconds fun h => decide (MovesYouLessThanAlone h))]

end Evidence

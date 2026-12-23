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

@[table] def weightTable : Table where
  cases := seconds.map (·.1)
  rows := [
    (``AddsItsFullWeight, trySeconds fun h =>
      decide (StillInDoubt h) && (weightGiven h).1 * (weightAlone h).2 == (weightGiven h).2 * (weightAlone h).1),
    (``AddsLessThanAlone, trySeconds fun h =>
      decide ((weightGiven h).1 * (weightAlone h).2 < (weightGiven h).2 * (weightAlone h).1)),
    (``AddsMoreThanAlone, trySeconds fun h =>
      decide ((weightGiven h).2 * (weightAlone h).1 < (weightGiven h).1 * (weightAlone h).2)),
    (``MovesYouMoreThanAlone, trySeconds fun h =>
      decide (((movesAlone h).1.natAbs : Int) * (movesGiven h).2 < ((movesGiven h).1.natAbs : Int) * (movesAlone h).2)),
    (``MovesYouLessThanAlone, trySeconds fun h =>
      decide (((movesGiven h).1.natAbs : Int) * (movesAlone h).2 < ((movesAlone h).1.natAbs : Int) * (movesGiven h).2))]

end Evidence

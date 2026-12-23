import Arguments.Areas.Evidence.Weight.Phrases
import Arguments.Core.Record

/-! How much each second voice adds, in every case where you'd already heard someone. -/

namespace Evidence
open Phrases Cases

def seconds : List (Lean.Name × (Σ p w, Hearing p w)) := [
  (``secondWitness, ⟨_, _, secondWitness⟩), (``sameTeacher, ⟨_, _, sameTeacher⟩), (``sharedBlindSpot, ⟨_, _, sharedBlindSpot⟩),
  (``followerWhoChoosesWell, ⟨_, _, followerWhoChoosesWell⟩),
  (``nineRepeatIt, ⟨_, _, nineRepeatIt⟩), (``carefulRepeater, ⟨_, _, carefulRepeater⟩),
  (``hiddenCopy, ⟨_, _, hiddenCopy⟩)]

def trySeconds (P : ∀ {p w : Nat}, Hearing p w → Bool) : List (Option Bool) :=
  seconds.map fun h => some (P h.2.2.2)

@[table] def weightTable : Table where
  cases := seconds.map (·.1)
  rows := [
    (``AddsItsFullWeight, trySeconds fun h =>
      (weightGiven h).1 * (weightAlone h).2 == (weightGiven h).2 * (weightAlone h).1),
    (``AddsLessThanAlone, trySeconds fun h =>
      decide ((weightGiven h).1 * (weightAlone h).2 < (weightGiven h).2 * (weightAlone h).1)),
    (``AddsMoreThanAlone, trySeconds fun h =>
      decide ((weightGiven h).2 * (weightAlone h).1 < (weightGiven h).1 * (weightAlone h).2))]

end Evidence

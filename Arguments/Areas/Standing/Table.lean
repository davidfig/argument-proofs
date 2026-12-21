import Arguments.Areas.Standing.Phrases
import Arguments.Core.Record

/-! Every phrase for "equal" tried on every case. -/

namespace Standing
open Phrases Cases

def decisions : List (Lean.Name × Decision) := [(``separateSchools, separateSchools),
  (``busRoute, busRoute), (``residentWithNoVote, residentWithNoVote),
  (``betterSchoolsAcrossTown, betterSchoolsAcrossTown)]

instance (P : Bool → Prop) [DecidablePred P] : Decidable (∀ g, P g) :=
  decidable_of_iff (P true ∧ P false) ⟨fun h g => match g with | true => h.1 | false => h.2, fun h => ⟨h _, h _⟩⟩
instance (d : Decision) : Decidable (GetJustAsGood d) := by unfold GetJustAsGood; infer_instance
instance (d : Decision) : Decidable (SortedByWho d) := by unfold SortedByWho; infer_instance
instance (d : Decision) : Decidable (EveryoneHeard d) := by unfold EveryoneHeard; infer_instance

def tryAll (P : Decision → Prop) [DecidablePred P] : List (Option Bool) :=
  decisions.map fun d => some (decide (P d.2))

@[table] def equalTable : Table where
  cases := decisions.map (·.1)
  rows := [(``GetJustAsGood, tryAll GetJustAsGood), (``SortedByWho, tryAll SortedByWho),
    (``EveryoneHeard, tryAll EveryoneHeard)]

end Standing

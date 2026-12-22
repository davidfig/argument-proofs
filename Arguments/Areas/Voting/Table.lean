import Arguments.Areas.Voting.Phrases
import Arguments.Core.Record

/-! The two phrases for "majority" tried on cases that tell them apart. -/

namespace Cases
open Phrases

/-- One group of 20 is ruined and twelve others aren't touched at all. -/
@[clear_case] def oneGroupRuined : Measure := List.replicate 12 0 ++ [-20]
/-- Most gain a little and one loses a lot. -/
@[clear_case] def mostGainOneLoses : Measure := [1, 1, 1, 1, -10]
/-- One gains a lot and everyone else is untouched. -/
@[clear_case] def oneGainsRestUntouched : Measure := [0, 0, 0, 0, 5]

end Cases

namespace Voting
open Phrases Cases

def measures : List (Lean.Name × Measure) :=
  [(``oneGroupRuined, oneGroupRuined), (``mostGainOneLoses, mostGainOneLoses),
   (``oneGainsRestUntouched, oneGainsRestUntouched)]

@[table] def majorityTable : Table where
  cases := measures.map (·.1)
  rows := [(``MostArentHurt, measures.map fun m => some (MostArentHurt m.2)),
           (``MostGain, measures.map fun m => some (MostGain m.2))]

end Voting

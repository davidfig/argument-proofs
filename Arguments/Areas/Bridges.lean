import Arguments.Areas.Power.Ledger
import Arguments.Areas.Standing.Ledger

/-! Where areas meet: one situation judged by more than one of them. -/

namespace Bridges
open Cases

/-- Being outvoted on a shared matter is no complaint about power. If what was voted for is separate
schools, it's a complaint about standing. The library can hold both at once, whatever the open
questions turn out to be, and until it had two areas it couldn't. -/
theorem same_vote_two_complaints (k : Power.Knobs) (k' : Standing.Knobs) (price : Nat) (g : Bool) :
    ¬ (Power.worlds k).complaintAboutPower ⟨lostTheVote, raised⟩ price ∧
    (Standing.worlds k').complaintAboutStanding Cases.separateSchools g :=
  ⟨Power.road k price, Standing.separate k' g⟩

end Bridges

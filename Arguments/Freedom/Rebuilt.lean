import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Freedom.Keeping
import Arguments.Freedom.Wanting

/-! "Free", rebuilt from what survived the digging, and tried on every clear case again.

Digging can fix one thing and break another, so the last step is always to climb back up.

BROKEN SINCE: `Watching/NothingToHide.lean` found a case this gets wrong. It counts how many people it
takes to stop me and never asks what they could make me pay, so a friend's frown ends my freedom. -/

namespace Ideas.Rebuilt
open Phrases Cases Ideas.Free Ideas.Wanting

/-- Free: in what's mine, what I want happens; it would take at least `t` people to change that;
and nobody can steer what I want. -/
def FreeTo (t : Nat) (l : Life 3 Issue) : Prop := LeftAloneUnlessAtLeast l.situation t ∧ NobodyCanSteer l.mind

/-- Every clear case, old and new. -/
theorem gets_every_case_right :
    ¬ FreeTo 2 ⟨cruelMaster, raised⟩ ∧ ¬ FreeTo 2 ⟨kindMaster, raised⟩ ∧
    ¬ FreeTo 2 ⟨enslavedByVote, raised⟩ ∧ ¬ FreeTo 2 ⟨shirtOnly, raised⟩ ∧
    ¬ FreeTo 2 happyPuppet ∧ FreeTo 2 ⟨lostTheVote, raised⟩ :=
  ⟨fun h => guarded_survives.cruel h.1, fun h => guarded_survives.kind h.1,
   fun h => guarded_survives.voted h.1, fun h => guarded_survives.shirt h.1,
   fun h => puppet_is_steered h.2, guarded_survives.road, raised_is_unsteered⟩

/-- The new case beats every definition in `Free.lean`, the strictest included. -/
theorem old_definitions_miss_the_puppet : NobodyCouldInterfereAndEqualSay happyPuppet.situation :=
  secure_with_say_survives.road

/-- Neither half can be dropped. -/
theorem both_halves_needed :
    (LeftAloneUnlessAtLeast happyPuppet.situation 2 ∧ ¬ FreeTo 2 happyPuppet) ∧
    (NobodyCanSteer raised ∧ ¬ FreeTo 2 ⟨kindMaster, raised⟩) :=
  ⟨⟨guarded_survives.road, fun h => puppet_is_steered h.2⟩,
   raised_is_unsteered, fun h => guarded_survives.kind h.1⟩

/-- How many people is enough? The clear cases need at least two. Nothing in them sets a number
above that: whoever is free at a higher bar is free at a lower one, and where to stop is a
judgment about acceptable risk. FLOOR. -/
theorem floor_how_guarded {t t' : Nat} (h : t ≤ t') (l : Life 3 Issue) (f : FreeTo t' l) : FreeTo t l :=
  ⟨⟨f.1.1, fun w i mine differs => Nat.le_trans h (f.1.2 w i mine differs)⟩, f.2⟩

/-- LATER: two is too few, since that frees a slave with two kind owners (`Ideas.Free`). -/
theorem two_is_too_few : FreeTo 2 ⟨twoOwners, raised⟩ := ⟨guarded_frees_two_owners_slave, raised_is_unsteered⟩

/-- The tolerant majority splits on exactly that number: free at two, not at three. -/
theorem same_life_two_verdicts :
    FreeTo 2 ⟨tolerantMajority, raised⟩ ∧ ¬ FreeTo 3 ⟨tolerantMajority, raised⟩ :=
  ⟨⟨split_on_the_majority.1, raised_is_unsteered⟩,
   fun h => absurd (h.1.2 opposed .life rfl (by decide)) (by decide)⟩

#print axioms gets_every_case_right
#print axioms Ideas.Keeping.nobody_is_secure
#print axioms Ideas.Keeping.size_without_spread
#print axioms Ideas.Keeping.paper_right_is_majority_rule

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"Free\", put back together"
  area := `Areas.power
  partOf := some `Ideas.Free.record
  question := "What does the definition look like after the digging, and does it still get every case right?"
  says := "Free: in what's yours, what you want happens; it would take several people to change that; and nobody can steer what you want. A later argument broke it."
  steps := [
    { verdict := .follows, by_ := ``gets_every_case_right,
      says := "It gets every clear case in this file right." },
    { verdict := .follows, by_ := ``both_halves_needed,
      says := "Neither half can be dropped." },
    { verdict := .undecided, by_ := ``same_life_two_verdicts,
      says := "The same life is free if two people are enough and not if it should take three." }]
  opponent := "It never asks what stopping you would cost you, so a friend's frown ends your freedom."
  endings := [
    .value "How many people should it take?",
    .model "What it would cost you isn't in the definition. Being watched showed that it has to be."]
  adds := [`Cases.happyPuppet, `Power.PlantedWants]
  stage := .dug

end Ideas.Rebuilt

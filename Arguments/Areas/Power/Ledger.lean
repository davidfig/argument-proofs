import Arguments.Areas.Power.Claims
import Arguments.Watching.NothingToHide
import Arguments.Schools.AddingNotTaking

/-! The ledger for power: every accepted claim, shown true together.

There isn't one world but a family, with a knob for each open question. A claim has to hold at
*every* setting, so no claim can quietly answer an open question. For each open question, one setting
says yes and another says no.

When a new claim comes in, one of three things happens:
1. It holds in every world. Add the proof.
2. It doesn't. Change the worlds until it does, and every proof below is re-tested. The ones that
   break are the older claims in tension with the new one.
3. No change works. Then there's a `@[clash]` to prove, and one side has to be reworded or marked
   `@[contested]`. Lean says they clash. It can't say which is wrong. -/

namespace Power
open Phrases Cases Ideas.Free Ideas.Wanting Ideas.Rebuilt Watching

/-- The open questions about power. -/
structure Knobs where
  /-- How much more than a trifle others may make you pay before it counts. -/
  bearable : Nat
  /-- How many more than three people it should take to override you. Two is too few (`TwoCouldTakeOver`). -/
  guard : Nat

/-- A complaint about power: your wants are steered, or too few people could make you pay too much. -/
def worlds (k : Knobs) : World where
  complaintAboutPower l price := ¬ NobodyCanSteer l.mind ∨
    (k.bearable + 1 < price ∧ ¬ LeftAloneUnlessAtLeast l.situation (k.guard + 3))
  bearable := k.bearable + 1

/-- Not guarded against a few, so not guarded against more. -/
theorem fewer_still {n : Nat} {I : Type} {s : Situation n I} {a b : Nat} (le : a ≤ b)
    (h : ¬ LeftAloneUnlessAtLeast s a) : ¬ LeftAloneUnlessAtLeast s b :=
  fun g => h ⟨g.1, fun w i mine d => Nat.le_trans le (g.2 w i mine d)⟩
theorem fewer {n : Nat} {I : Type} {s : Situation n I} {t : Nat} (h : ¬ LeftAloneUnlessAtLeast s 2) :
    ¬ LeftAloneUnlessAtLeast s (t + 3) := fewer_still (by omega) h

theorem cruel (k : Knobs) : CruelOwnersSlave (worlds k) := fun _ h => .inr ⟨h, fewer guarded_survives.cruel⟩
theorem shirt (k : Knobs) : OnlyTheShirt (worlds k) := fun _ h => .inr ⟨h, fewer guarded_survives.shirt⟩
theorem kind (k : Knobs) : KindOwnersSlave (worlds k) := fun _ h => .inr ⟨h, fewer guarded_survives.kind⟩
theorem voted (k : Knobs) : EnslavedByVote (worlds k) := fun _ h => .inr ⟨h, fewer guarded_survives.voted⟩
theorem road (k : Knobs) : LosingASharedVote (worlds k) := fun _ h =>
  h.elim (· raised_is_unsteered) (·.2 (secure_is_guarded _ lost_the_vote_secure _))
theorem unanimous_road_secure : NobodyCouldInterfere roadNeedsEveryone := fun w i mine => by
  cases i <;> first | rfl | exact absurd mine (by decide)
theorem unanimous (k : Knobs) : UnanimousRoad (worlds k) := fun _ h =>
  h.elim (· raised_is_unsteered) (·.2 (secure_is_guarded _ unanimous_road_secure _))
theorem planted (k : Knobs) : PlantedWants (worlds k) := fun _ => .inl puppet_is_steered
theorem power (k : Knobs) : UnstoppablePower (worlds k) := fun l _ heavy h =>
  let ⟨p, o⟩ := (unstopped_iff_overridden l.situation).mp h
  .inr ⟨heavy, fewer (overridden_is_unguarded _ p o)⟩
theorem noPower (k : Knobs) : NoPowerNoComplaint (worlds k) := fun _ _ secure free h =>
  h.elim (· free) (·.2 (secure_is_guarded _ secure _))
theorem outsider (k : Knobs) : FullRightsNoVote (worlds k) := fun price =>
  noPower k _ price split_on_the_outsider.1 raised_is_unsteered
theorem frown (k : Knobs) : FriendsFrown (worlds k) := fun h =>
  h.elim (· raised_is_unsteered) fun h => absurd h.1 (by show ¬ (k.bearable + 1 < 1); omega)

theorem two (k : Knobs) : TwoCouldTakeOver (worlds k) := fun _ h =>
  .inr ⟨h, fewer_still (Nat.le_add_left 3 k.guard) fun g => same_life_two_verdicts.2 ⟨g, raised_is_unsteered⟩⟩

/-- Three of five are enough to take my life over, so I'm not guarded against four. -/
theorem three_of_five : ¬ LeftAloneUnlessAtLeast toleratedByFive 4 := fun g =>
  absurd (g.2 (fun p _ => decide (3 ≤ p.val)) .life rfl (by decide)) (by decide)

/-- Both answers are still open: yes if it should take four people, no if three are enough. -/
theorem three_open : (∃ k, ThreeCouldTakeOver (worlds k)) ∧ ∃ k, ¬ ThreeCouldTakeOver (worlds k) :=
  ⟨⟨⟨0, 1⟩, fun _ h => .inr ⟨h, three_of_five⟩⟩,
   ⟨⟨0, 0⟩, fun h => (h 2 (by show 0 + 1 < 2; omega)).elim (· raised_is_unsteered)
      (·.2 (more_people_more_guarded 2 4))⟩⟩

end Power

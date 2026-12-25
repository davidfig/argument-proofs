import Arguments.Areas.Power.World
import Arguments.Freedom.Rebuilt
import Arguments.Government.Federalist10.Deeper.Power

/-! What the library holds about power.

The clear cases come from `Free.lean` and `Rebuilt.lean`, and the claim about power from Madison and
Brutus (`Government/Federalist10/Deeper/Power.lean`), who both rely on it. -/

namespace Power
open Phrases Cases Ideas.Free Ideas.Wanting Ideas.Rebuilt

/-- A cruel owner's slave has a complaint. -/
@[claim] def CruelOwnersSlave (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨cruelMaster, raised⟩ price

/-- Being allowed to choose your shirt doesn't change that. -/
@[claim] def OnlyTheShirt (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨shirtOnly, raised⟩ price

/-- A resident with full rights and no vote has no complaint about power over what's theirs. (They
may have a different one: see `Areas/Standing`.) -/
@[claim] def FullRightsNoVote (c : Power.World) : Prop :=
  ∀ price, ¬ c.complaintAboutPower ⟨protectedOutsider, raised⟩ price

/-- If two people could take over your life by agreeing, you have a complaint, though neither wants to.
That's a slave with two kind owners. -/
@[claim] def TwoCouldTakeOver (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨tolerantMajority, raised⟩ price

/-- OPEN: do you still have one when it would take three? How few is a few? -/
@[open_question] def ThreeCouldTakeOver (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨toleratedByFive, raised⟩ price

/-- A kind owner's slave has a complaint, though the owner never acts against them. -/
@[claim] def KindOwnersSlave (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨kindMaster, raised⟩ price

/-- Someone enslaved by a fair vote has a complaint. -/
@[claim] def EnslavedByVote (c : Power.World) : Prop :=
  ∀ price, c.bearable < price → c.complaintAboutPower ⟨enslavedByVote, raised⟩ price

/-- Losing a fair vote about a shared road is no complaint. -/
@[claim] def LosingASharedVote (c : Power.World) : Prop :=
  ∀ price, ¬ c.complaintAboutPower ⟨lostTheVote, raised⟩ price

/-- Nor is a shared road that needs everyone to agree. -/
@[claim] def UnanimousRoad (c : Power.World) : Prop :=
  ∀ price, ¬ c.complaintAboutPower ⟨roadNeedsEveryone, raised⟩ price

/-- Someone whose wants are set by another has a complaint, whatever they get. -/
@[claim] def PlantedWants (c : Power.World) : Prop :=
  ∀ price, c.complaintAboutPower happyPuppet price

/-- Madison and Brutus: if someone could act against you in your own affairs and nobody could stop
them, that's already a complaint, whether or not they do. As first stated, for any power at all.
TURNED AWAY: a friend's frown breaks it (`Watching/NothingToHide.lean`). -/
@[contested] def AnyUnstoppablePower (c : Power.World) : Prop :=
  ∀ {n : Nat} {I : Type} (l : Life n I) (price : Nat),
    SomeoneCouldHarmUnstopped (societyOf l.situation) → c.complaintAboutPower l price

/-- The same claim, repaired: it's a complaint when what they could make you pay is more than you
should have to bear. -/
@[claim] def UnstoppablePower (c : Power.World) : Prop :=
  ∀ {n : Nat} {I : Type} (l : Life n I) (price : Nat), c.bearable < price →
    SomeoneCouldHarmUnstopped (societyOf l.situation) → c.complaintAboutPower l price

/-- What unstoppable power looks like for one person: somebody can override me alone. -/
theorem unstopped_iff_overridden {n : Nat} {I : Type} (s : Situation n I) :
    SomeoneCouldHarmUnstopped (societyOf s) ↔ ∃ p, CanOverrideAlone s p :=
  ⟨fun ⟨p, _, h, _⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, trivial, h, fun _ c => c⟩⟩

/-- Two arguments meet: if some one person could override me, I'm not left alone unless at least
two turn on me. So the freedom definition already includes Madison's claim about power. -/
theorem overridden_is_unguarded {n : Nat} {I : Type} (s : Situation n I) (p : Fin n)
    (h : CanOverrideAlone s p) : ¬ LeftAloneUnlessAtLeast s 2 := by
  intro g
  obtain ⟨_, w, i, mine, others, differs⟩ := h
  have two := g.2 w i mine differs
  have one : against w s.me i ≤ count (fun q => q == p) := by
    unfold against count
    refine List.countP_mono_left fun q _ hq => ?_
    by_cases e : q = p
    · simp [e]
    · simp [others q e] at hq
  rw [count_one] at one
  omega

end Power

import Arguments.Areas.Governing.Rule.Phrases

/-! ## Getting free by force -/

/-- Someone whose life has been taken over, and what they did to get free. -/
structure Escape (n : Nat) where
  /-- Who is holding them. -/
  holding : Fin n → Bool
  /-- Whom they killed. -/
  killed : Fin n → Bool
  /-- They're held by a fair legal system, as a convicted robber is. -/
  heldFairly : Bool
  /-- Would they get free by killing exactly these people, for every group they might kill? This goes by what
  they had good reason to believe at the time, and not by what turned out to be true. -/
  freeBy : (Fin n → Bool) → Bool

namespace Phrases

/-- They only killed people who were holding them. -/
@[phrase "self-defense"]
def OnlyTheirHolders {n : Nat} (e : Escape n) : Prop := ∀ p, e.killed p = true → e.holding p = true

/-- Everyone they killed was needed: it got them free, and sparing any one of them wouldn't have. -/
@[phrase "self-defense"]
def EachOneWasNeeded {n : Nat} (e : Escape n) : Prop := e.freeBy e.killed = true ∧
  ∀ p, e.killed p = true → e.freeBy (fun q => e.killed q && !(q == p)) = false

/-- Nothing they could do would have got them free. -/
@[phrase "self-defense"]
def NothingWouldHaveFreedThem {n : Nat} (e : Escape n) : Prop := ∀ others, e.freeBy others = false

/-- They got free by the way that killed fewest. -/
@[phrase "self-defense"]
def NoWayKilledFewer {n : Nat} (e : Escape n) : Prop :=
  ∀ others, e.freeBy others = true → count e.killed ≤ count others

end Phrases

/-! ## Cases -/

namespace Cases
open Phrases

/-! ### Getting free

Person four is held by zero and one. Two and three have nothing to do with it. -/

def theHolders : Fin 5 → Bool := fun p => decide (p.val ≤ 1)

/-- One of the two stands at the door, and killing that one is the only way out. CLEAR: no wrong. -/
@[clear_case] def killedTheOneAtTheDoor : Escape 5 := ⟨theHolders, fun p => p == 0, false, fun k => k 0⟩
/-- The only way out is over a bystander. CLEAR: a wrong. Ruled by the library's owner, 2026-12-21. -/
@[clear_case] def killedABystander : Escape 5 := ⟨theHolders, fun p => p == 2, false, fun k => k 2⟩
/-- They kill everyone holding them, and knew they could walk out after the first. CLEAR: a wrong. The second
killing is revenge, and isn't getting free. (If they had good reason to fear the second, it's another case.) -/
@[clear_case] def killedThemAllAnyway : Escape 5 := ⟨theHolders, theHolders, false, fun k => k 0⟩
/-- They kill everyone holding them, and nothing less would have worked. OPEN: is there a number that's
too many, even then? -/
@[open_case] def killedThemAllAndHadTo : Escape 5 := ⟨theHolders, theHolders, false, fun k => k 0 && k 1⟩
/-- A robber, jailed by a fair legal system, kills the guard at the door. CLEAR: a wrong. -/
@[clear_case] def robberKilledAGuard : Escape 5 := ⟨theHolders, fun p => p == 0, true, fun k => k 0⟩
/-- Three hold someone. Two guard the front and one the back. They left by the front, knowing about the
back. OPEN: did they have to go the way that killed fewer? -/
@[open_case] def tookTheFrontDoor : Escape 5 :=
  ⟨fun p => decide (p.val ≤ 2), fun p => decide (p.val ≤ 1), false, fun k => (k 0 && k 1) || k 2⟩
/-- Someone held for life, with no way out at all, kills one of the people holding them. OPEN. -/
@[open_case] def killedWithNoHope : Escape 5 := ⟨theHolders, fun p => p == 0, false, fun _ => false⟩

end Cases

import Arguments.Areas.Governing.Escape.Phrases
import Arguments.Core.Settings

/-! What the library holds about one thing in dispute, with an open question for each place it can't yet decide. -/

/-- What's in dispute: when getting free by force goes too far. -/
structure Governing.EscapeWrong where
  /-- This person did wrong in how they got free, though they were right to get free. -/
  wrongInGettingFree : {n : Nat} → Escape n → Prop

namespace Governing
open Phrases Cases

/-- Killing the one person in the way of getting free is no wrong. -/
@[claim] def OneAtTheDoor (c : EscapeWrong) : Prop := ¬ c.wrongInGettingFree killedTheOneAtTheDoor

/-- Killing a bystander is a wrong, even if it was the only way out. -/
@[claim] def KilledABystander (c : EscapeWrong) : Prop := c.wrongInGettingFree killedABystander

/-- Killing someone who no longer had to be killed is a wrong, though they had been holding you. -/
@[claim] def KilledThemAllAnyway (c : EscapeWrong) : Prop := c.wrongInGettingFree killedThemAllAnyway

/-- "They were holding a slave, so they had it coming": killing your holders is never a wrong. -/
@[contested] def HoldersHaveItComing (c : EscapeWrong) : Prop :=
  ∀ {n : Nat} (e : Escape n), OnlyTheirHolders e → ¬ c.wrongInGettingFree e

@[clash] theorem holding_isnt_a_death_sentence (c : EscapeWrong) (coming : HoldersHaveItComing c)
    (anyway : KilledThemAllAnyway c) : False := coming killedThemAllAnyway (fun _ h => h) anyway

/-- "Whatever it takes": if everyone you killed was needed, it's never a wrong. -/
@[contested] def WhateverItTakes (c : EscapeWrong) : Prop :=
  ∀ {n : Nat} (e : Escape n), EachOneWasNeeded e → ¬ c.wrongInGettingFree e

theorem bystander_was_needed : EachOneWasNeeded killedABystander := ⟨by decide, by decide⟩

@[clash] theorem need_isnt_enough (c : EscapeWrong) (takes : WhateverItTakes c) (bystander : KilledABystander c) :
    False := takes killedABystander bystander_was_needed bystander

/-- Someone held by a fair legal system does wrong by killing a guard to get out. -/
@[claim] def RobberKilledAGuard (c : EscapeWrong) : Prop := c.wrongInGettingFree robberKilledAGuard

/-- "They only killed people holding them, and only because they had to": then it's never a wrong. -/
@[contested] def HoldersAndNeedAreEnough (c : EscapeWrong) : Prop :=
  ∀ {n : Nat} (e : Escape n), OnlyTheirHolders e → EachOneWasNeeded e → ¬ c.wrongInGettingFree e

@[clash] theorem it_matters_why_they_were_held (c : EscapeWrong) (enough : HoldersAndNeedAreEnough c)
    (robber : RobberKilledAGuard c) : False :=
  enough robberKilledAGuard (by unfold OnlyTheirHolders; decide) ⟨by decide, by decide⟩ robber

/-- OPEN: is it a wrong to go the way that kills more, when each death was needed that way? -/
@[open_question] def TookTheFrontDoor (c : EscapeWrong) : Prop := c.wrongInGettingFree tookTheFrontDoor

/-- OPEN: is it a wrong to kill someone holding you for life, when it can't get you free? -/
@[open_question] def KilledWithNoHope (c : EscapeWrong) : Prop := c.wrongInGettingFree killedWithNoHope

/-- OPEN: is it a wrong to kill everyone holding you, when nothing less would have got you free? -/
@[open_question] def KilledThemAllAndHadTo (c : EscapeWrong) : Prop := c.wrongInGettingFree killedThemAllAndHadTo

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- How many of your holders beyond the first you may kill, when each one is needed. -/
@[knob] def mayKillMore : Knob := ⟨decl_name%⟩
/-- Whether they had to go the way that killed fewest. -/
@[knob] def mustKillFewest : Knob := ⟨decl_name%⟩
/-- Whether killing a holder is excused when nothing could have got them free. -/
@[knob] def noHopeIsExcused : Knob := ⟨decl_name%⟩

@[meaning] def escapeWrongs (s : Settings) : EscapeWrong where
  wrongInGettingFree e := e.heldFairly = true ∨ ¬ OnlyTheirHolders e ∨
    ¬ (EachOneWasNeeded e ∨ ((s.yes noHopeIsExcused) = true ∧ NothingWouldHaveFreedThem e)) ∨
    ((s.yes mustKillFewest) = true ∧ ¬ NoWayKilledFewer e) ∨ (s.num mayKillMore) + 1 < count e.killed

/-- Nothing against it, so no wrong. -/
theorem excused (s : Settings) {n : Nat} {e : Escape n} (held : e.heldFairly = false) (holders : OnlyTheirHolders e)
    (need : EachOneWasNeeded e ∨ ((s.yes noHopeIsExcused) = true ∧ NothingWouldHaveFreedThem e))
    (fewest : (s.yes mustKillFewest) = true → NoWayKilledFewer e) (few : count e.killed ≤ (s.num mayKillMore) + 1) :
    ¬ (escapeWrongs s).wrongInGettingFree e := fun h => by
  rcases h with h | h | h | h | h
  · rw [held] at h; exact absurd h (by decide)
  · exact h holders
  · exact h need
  · exact h.2 (fewest h.1)
  · omega

theorem door_fewest : NoWayKilledFewer killedTheOneAtTheDoor := fun others h => by
  have one : count killedTheOneAtTheDoor.killed = 1 := by decide
  rw [one]
  exact List.countP_pos_iff.mpr ⟨0, List.mem_finRange _, h⟩

theorem door (s : Settings) : OneAtTheDoor (escapeWrongs s) :=
  excused s rfl (by unfold OnlyTheirHolders; decide) (.inl ⟨by decide, by decide⟩) (fun _ => door_fewest)
    (by have one : count killedTheOneAtTheDoor.killed = 1 := by decide
        omega)

theorem bystander (s : Settings) : KilledABystander (escapeWrongs s) :=
  .inr (.inl fun h => absurd (h 2 (by decide)) (by decide))

theorem anyway (s : Settings) : KilledThemAllAnyway (escapeWrongs s) :=
  .inr (.inr (.inl fun h => h.elim (fun h => absurd (h.2 1 (by decide)) (by decide))
    fun h => absurd (h.2 theHolders) (by decide)))

theorem robber_guard (s : Settings) : RobberKilledAGuard (escapeWrongs s) := .inl rfl

theorem had_to_needed : EachOneWasNeeded killedThemAllAndHadTo := ⟨by decide, by decide⟩

theorem had_to_open :
    (∃ s, KilledThemAllAndHadTo (escapeWrongs s)) ∧ ∃ s, ¬ KilledThemAllAndHadTo (escapeWrongs s) :=
  ⟨⟨Settings.none, .inr (.inr (.inr (.inr (by decide))))⟩,
   ⟨(Settings.none.set mayKillMore 1), excused _ rfl (fun _ x => x) (.inl had_to_needed)
      (fun h => absurd h (by decide)) (by decide)⟩⟩

theorem front_needed : EachOneWasNeeded tookTheFrontDoor := ⟨by decide, by decide⟩

theorem back_was_cheaper : ¬ NoWayKilledFewer tookTheFrontDoor := fun h =>
  absurd (h (fun p => p == 2) (by decide)) (by decide)

theorem front_door_open : (∃ s, TookTheFrontDoor (escapeWrongs s)) ∧ ∃ s, ¬ TookTheFrontDoor (escapeWrongs s) :=
  ⟨⟨((Settings.none.set mayKillMore 1).set mustKillFewest 1), .inr (.inr (.inr (.inl ⟨rfl, back_was_cheaper⟩)))⟩,
   ⟨(Settings.none.set mayKillMore 1), excused _ rfl (by unfold OnlyTheirHolders; decide)
      (.inl front_needed) (fun h => absurd h (by decide)) (by decide)⟩⟩

theorem no_hope_open : (∃ s, KilledWithNoHope (escapeWrongs s)) ∧ ∃ s, ¬ KilledWithNoHope (escapeWrongs s) :=
  ⟨⟨Settings.none, .inr (.inr (.inl fun h => h.elim
      (fun h => absurd h.1 (by decide)) fun h => absurd h.1 (by decide)))⟩,
   ⟨(Settings.none.set noHopeIsExcused 1), excused _ rfl (by unfold OnlyTheirHolders; decide)
      (.inr ⟨rfl, fun _ => rfl⟩) (fun h => absurd h (by decide)) (by decide)⟩⟩

end Governing

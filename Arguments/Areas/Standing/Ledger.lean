import Arguments.Areas.Standing.Phrases

/-! What the library holds about being treated as an equal, all true together. It works the way
`Areas/Power/Ledger.lean` does: a knob for each open question. -/

/-- What's in dispute: who can object to how a decision treats them. -/
structure Standing.World where
  /-- This group can object to what the decision treats them *as*, whoever made it. -/
  complaintAboutStanding : Decision → Bool → Prop

namespace Standing
open Phrases Cases

/-- Sorting people by who they are gives them a complaint, however good what they get is. -/
@[claim] def SortedByWhoYouAre (s : World) : Prop :=
  ∀ d, SortedByWho d → ∀ g, s.complaintAboutStanding d g

/-- Children in schools separated by race have a complaint. -/
@[claim] def SeparateSchools (s : World) : Prop := ∀ g, s.complaintAboutStanding separateSchools g

/-- Getting different things because of different needs is no complaint. -/
@[claim] def DifferentNeeds (s : World) : Prop := ∀ g, ¬ s.complaintAboutStanding busRoute g

/-- "Separate but equal": if what each group gets is just as good, nobody has a complaint. -/
@[contested] def SeparateButEqual (s : World) : Prop :=
  ∀ d, GetJustAsGood d → ∀ g, ¬ s.complaintAboutStanding d g

@[clash] theorem separate_isnt_equal (s : World) (equal : SeparateButEqual s)
    (schools : SeparateSchools s) : False := equal separateSchools rfl true (schools true)

/-- "Equal means the same": if you get less, you have a complaint. -/
@[contested] def EqualMeansTheSame (s : World) : Prop :=
  ∀ d g, d.gets g < d.gets (!g) → s.complaintAboutStanding d g

@[clash] theorem the_same_forbids_the_bus (s : World) (same : EqualMeansTheSame s)
    (bus : DifferentNeeds s) : False := bus false (same busRoute false (by decide))

/-- OPEN: does someone with no say have a complaint, even if they get the same as everyone? -/
@[open_question] def NoSay (s : World) : Prop := s.complaintAboutStanding residentWithNoVote false

/-- OPEN: do children have a complaint when schools are better across town? -/
@[open_question] def BetterAcrossTown (s : World) : Prop :=
  s.complaintAboutStanding betterSchoolsAcrossTown false

/-- The open questions about standing. -/
structure Knobs where
  /-- Whether being left out of a decision is a complaint in itself. -/
  sayMatters : Bool
  /-- Whether getting less because of where you live is one. -/
  placeMatters : Bool

def worlds (k : Knobs) : World where
  complaintAboutStanding d g := SortedByWho d ∨
    (k.sayMatters = true ∧ d.heard g = false) ∨
    (k.placeMatters = true ∧ d.ground = .whereTheyLive ∧ d.gets g < d.gets (!g))

theorem sorted (k : Knobs) : SortedByWhoYouAre (worlds k) := fun _ h _ => .inl h
theorem separate (k : Knobs) : SeparateSchools (worlds k) := fun g => sorted k separateSchools rfl g
theorem needs (k : Knobs) : DifferentNeeds (worlds k) := fun g h => by
  rcases h with h | h | h
  · exact absurd h (by unfold SortedByWho; decide)
  · exact absurd h.2 (by cases g <;> decide)
  · exact absurd h.2.1 (by decide)

theorem say_open : (∃ k, NoSay (worlds k)) ∧ ∃ k, ¬ NoSay (worlds k) :=
  ⟨⟨⟨true, false⟩, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨⟨false, false⟩, fun h => by
    rcases h with h | h | h
    · exact absurd h (by unfold SortedByWho; decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)⟩⟩

theorem place_open : (∃ k, BetterAcrossTown (worlds k)) ∧ ∃ k, ¬ BetterAcrossTown (worlds k) :=
  ⟨⟨⟨false, true⟩, .inr (.inr ⟨rfl, rfl, by decide⟩)⟩, ⟨⟨false, false⟩, fun h => by
    rcases h with h | h | h
    · exact absurd h (by unfold SortedByWho; decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)⟩⟩

end Standing

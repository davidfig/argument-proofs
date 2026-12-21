import Arguments.Core.Tools
import Arguments.Core.Record

/-! Stress test: the argument treats liberty as all or nothing. What if it comes in degrees?
Level 0 is no liberty, 1 is limited liberty, 2 is full liberty. -/

namespace Federalist10.DegreesOfLiberty

/-- Grant that no liberty is unacceptable and full liberty breeds faction. It still doesn't
follow that every acceptable level breeds faction: limited liberty is the counterexample. -/
theorem degrees_break_it :
    ¬ ∀ (acceptable breedsFaction : Nat → Prop),
      ¬ acceptable 0 → breedsFaction 2 →
      ∀ level, acceptable level → breedsFaction level := by
  intro h
  exact absurd (h (fun l => 1 ≤ l) (fun l => l = 2) (by simp) rfl 1 (Nat.le_refl 1)) (by decide)

/-! ## The record -/

@[argument] def record : Argument where
  title := "What if liberty comes in degrees?"
  area := `Areas.government
  partOf := some `Federalist10.Detailed.record
  question := "Does the argument survive if liberty isn't all or nothing?"
  says := "No. No liberty is unacceptable and full liberty breeds faction, but a limited liberty might do neither."
  steps := [
    { verdict := .fails, by_ := ``degrees_break_it,
      says := "Limited liberty is acceptable here and doesn't breed faction." }]
  opponent := "There may be no such level in the world: any liberty worth having might bring faction with it."
  endings := [
    .fact "Is there a level of liberty that's acceptable and doesn't breed faction?"]

end Federalist10.DegreesOfLiberty

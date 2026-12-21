import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Phrases

/-!
Under the facts in `OneValue`. "Unremovable rulers wrong people" and "united majorities wrong
people" are one claim about two groups: a group that could gain at others' expense, has the
power to, and can't be stopped. Once that's said directly, "they will" isn't needed: being
left open to it is the problem.
-/

namespace Federalist10.Deeper.Power

open Phrases

-- `Society` and `SomeoneCouldHarmUnstopped` are in `Areas/Power/Phrases.lean`.

/-! ## One law, several groups -/

/-- Rulers: if only the people could stop them, and the people can't, everyone is left open. -/
theorem unremovable_rulers (s : Society) (rulers people : s.Group) (gain : s.couldGain rulers)
    (power : s.hasPower rulers) (no_one_else : ∀ h, s.checks h rulers → h = people)
    (cannot_remove : ¬ s.checks people rulers) : SomeoneCouldHarmUnstopped s :=
  ⟨rulers, gain, power, fun h c => cannot_remove (no_one_else h c ▸ c)⟩

/-- A majority: if the only thing holding it back was being unable to unite, then once it has
power everyone else is left open. Read `majority` as Congress and it's the same proof. -/
theorem united_majority (s : Society) (majority : s.Group) (gain : s.couldGain majority)
    (power : s.hasPower majority) (nothing_else_stops_it : ∀ h, ¬ s.checks h majority) :
    SomeoneCouldHarmUnstopped s :=
  ⟨majority, gain, power, nothing_else_stops_it⟩

/-! ## What the value demands -/

theorem every_power_is_checked (s : Society) (safe : ¬ SomeoneCouldHarmUnstopped s) (g : s.Group)
    (gain : s.couldGain g) (power : s.hasPower g) : ∃ h, s.checks h g :=
  Classical.byContradiction fun none => safe ⟨g, gain, power, fun h c => none ⟨h, c⟩⟩

/-- If conscience doesn't count as a check, power has to be divided: no safe society has just
one powerful group, not even the majority. -/
theorem power_must_be_divided (s : Society) (safe : ¬ SomeoneCouldHarmUnstopped s)
    (anyone_could_gain : ∀ g, s.couldGain g)
    (checking_takes_power : ∀ h g, s.checks h g → s.hasPower h)
    (conscience_is_no_check : ∀ g, ¬ s.checks g g)
    (someone_has_power : ∃ g, s.hasPower g) :
    ∃ g h, g ≠ h ∧ s.hasPower g ∧ s.hasPower h :=
  have ⟨g, power⟩ := someone_has_power
  have ⟨h, c⟩ := every_power_is_checked s safe g (anyone_could_gain g) power
  ⟨g, h, fun same => conscience_is_no_check g (by rw [← same] at c; exact c), power,
    checking_takes_power h g c⟩

/-- Who guards the guardians? Checks can't be a ladder, with each group checked by one above it:
a ladder with a top leaves the top unchecked. So in a safe society the checks run in a circle. -/
theorem no_safe_ladder (s : Society) (safe : ¬ SomeoneCouldHarmUnstopped s)
    (anyone_could_gain : ∀ g, s.couldGain g)
    (checking_takes_power : ∀ h g, s.checks h g → s.hasPower h)
    (someone_has_power : ∃ g, s.hasPower g)
    (rung : s.Group → Nat) (top : Nat) (has_a_top : ∀ g, rung g ≤ top)
    (checked_from_above : ∀ h g, s.checks h g → rung g < rung h) : False := by
  have climb : ∀ n, ∃ g, s.hasPower g ∧ n ≤ rung g := by
    intro n
    induction n with
    | zero =>
      have ⟨g, p⟩ := someone_has_power
      exact ⟨g, p, Nat.zero_le _⟩
    | succ n ih =>
      have ⟨g, p, le⟩ := ih
      have ⟨h, c⟩ := every_power_is_checked s safe g (anyone_could_gain g) p
      exact ⟨h, checking_takes_power h g c, Nat.lt_of_le_of_lt le (checked_from_above h g c)⟩
  have ⟨g, _, le⟩ := climb (top + 1)
  have := has_a_top g
  omega

/-! ## What it doesn't demand -/

/-- Two powerful groups, each able to stop the other, in a small society. -/
def smallWithChecks : Society where
  Group := Bool
  couldGain _ := True
  hasPower _ := True
  checks h g := h ≠ g
  large := False

/-- It's safe. So being large isn't required: size is one check among others. -/
theorem size_is_not_required : ¬ SomeoneCouldHarmUnstopped smallWithChecks ∧ ¬ smallWithChecks.large := by
  refine ⟨?_, id⟩
  intro ⟨g, _, _, unchecked⟩
  exact unchecked (!g) (by cases g <;> simp [smallWithChecks])

/-- Groups acting together are out of reach if everyone who could stop them has joined. -/
def OutOfReach (s : Society) (together : s.Group → Prop) :=
  (∃ g, together g ∧ s.hasPower g) ∧ ∀ g h, together g → s.checks h g → together h

/-- Even a circle of checks fails if the groups team up. -/
theorem teaming_up_breaks_the_circle :
    ¬ SomeoneCouldHarmUnstopped smallWithChecks ∧ ∃ together, OutOfReach smallWithChecks together :=
  ⟨size_is_not_required.1, fun _ => True, ⟨true, trivial, trivial⟩, fun _ _ _ _ => trivial⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Someone could harm the others and nobody could stop them"
  area := `Areas.power
  partOf := some `Federalist10.oneValueRecord
  question := "What do tyrants and oppressive majorities have in common?"
  says := "It's one complaint about two groups. You don't need to show that they'll abuse the power: being left open to it is the problem."
  steps := [
    { verdict := .follows, by_ := ``unremovable_rulers,
      says := "Rulers the people can't remove leave everyone open." },
    { verdict := .follows, by_ := ``united_majority,
      says := "So does a majority that nothing else can stop." },
    { verdict := .follows, by_ := ``power_must_be_divided,
      says := "So power has to be divided, if conscience doesn't count as a check." },
    { verdict := .follows, by_ := ``no_safe_ladder,
      says := "Checks can't be a ladder: whoever is at the top is unchecked. They have to run in a circle." },
    { verdict := .follows, by_ := ``size_is_not_required,
      says := "A small society with checks is safe, so size isn't required." },
    { verdict := .fails, by_ := ``teaming_up_breaks_the_circle,
      says := "Even a circle of checks fails if the groups team up." }]
  opponent := "Everyone has some power over someone. If merely having it is a wrong, everything is (see being watched)."
  endings := [
    .fact "Will the groups that check each other team up?",
    .value "Should we guard against possible abuse, or only actual abuse?"]
  adds := [`Phrases.SomeoneCouldHarmUnstopped, `Power.AnyUnstoppablePower]
  stage := .dug

end Federalist10.Deeper.Power

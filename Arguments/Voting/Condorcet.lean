import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Premises

/-!
Condorcet's paradox: "the group should do what the majority wants" assumes the majority wants
something. Three voters are enough to show that it may not.

This one is settled: it needs no premises about the world.
-/

namespace Voting.Condorcet

inductive Choice | A | B | C
  deriving DecidableEq

inductive Voter | ann | ben | cat

open Choice Voter

/-- Each voter gives every choice a place: 1 is best. -/
abbrev Ballots := Voter → Choice → Nat

abbrev Prefers (b : Ballots) (v : Voter) (x y : Choice) : Prop := b v x < b v y

/-- At least two of the three voters prefer `x` to `y`. -/
abbrev MajorityPrefers (b : Ballots) (x y : Choice) : Prop :=
  2 ≤ ([ann, ben, cat].filter (fun v => decide (Prefers b v x y))).length

/-- Ann ranks A, B, C. Ben ranks B, C, A. Cat ranks C, A, B. -/
def example_ballots : Ballots
  | ann, A => 1 | ann, B => 2 | ann, C => 3
  | ben, B => 1 | ben, C => 2 | ben, A => 3
  | cat, C => 1 | cat, A => 2 | cat, B => 3

/-- Every single voter is consistent: if they prefer x to y and y to z, they prefer x to z. -/
theorem each_voter_is_consistent (b : Ballots) (v : Voter) (x y z : Choice)
    (xy : Prefers b v x y) (yz : Prefers b v y z) : Prefers b v x z :=
  Nat.lt_trans xy yz

/-- The majority goes round in a circle. -/
theorem majority_goes_in_a_circle :
    MajorityPrefers example_ballots A B ∧ MajorityPrefers example_ballots B C ∧
    MajorityPrefers example_ballots C A := by
  decide

/-- So the majority isn't consistent, even though every voter is. -/
theorem majority_is_not_consistent :
    ¬ ∀ (b : Ballots) (x y z : Choice),
      MajorityPrefers b x y → MajorityPrefers b y z → MajorityPrefers b x z := by
  intro h
  exact absurd (h example_ballots A B C (by decide) (by decide)) (by decide)

/-- Whatever the group picks, a majority prefers something else. -/
theorem every_choice_is_beaten (x : Choice) : ∃ y, MajorityPrefers example_ballots y x := by
  cases x
  · exact ⟨C, by decide⟩
  · exact ⟨A, by decide⟩
  · exact ⟨B, by decide⟩

/-- "Always pick something no majority would swap for another choice" can't be done. -/
theorem no_rule_always_satisfies_the_majority :
    ¬ ∃ pick : Ballots → Choice, ∀ b y, ¬ MajorityPrefers b y (pick b) := by
  intro ⟨pick, satisfied⟩
  have ⟨y, beaten⟩ := every_choice_is_beaten (pick example_ballots)
  exact satisfied example_ballots y beaten

#premises no_rule_always_satisfies_the_majority

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"The group should do what the majority wants\""
  area := `Areas.voting
  source := some {
    author := "Marquis de Condorcet"
    title := "Essay on the Application of Analysis to the Probability of Majority Decisions"
    date := "1785" }
  question := "Does a majority always want something?"
  says := "Three voters are enough for the majority to prefer A to B, B to C and C to A. So sometimes there is no such thing as what the majority wants."
  steps := [
    { verdict := .follows, by_ := ``each_voter_is_consistent,
      says := "Each voter is consistent." },
    { verdict := .fails, by_ := ``majority_is_not_consistent,
      says := "The majority isn't." },
    { verdict := .follows, by_ := ``every_choice_is_beaten,
      says := "Whatever the group picks, a majority prefers something else." },
    { verdict := .follows, by_ := ``no_rule_always_satisfies_the_majority,
      says := "So no rule always picks something no majority would swap." }]
  opponent := "Real votes rarely go in a circle, and choosing between two things never does."
  endings := [
    .proved "Settled. It needs no facts about the world.",
    .fact "How often do real votes go in a circle?"]

end Voting.Condorcet

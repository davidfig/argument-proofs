import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Freedom.Free

/-! What is a say worth?

`Free.lean` left this open: someone with full rights and no vote. Is a say *part* of being free,
or only a way of protecting it? The move here is to take one answer, "it's for protection", and
measure how much protection it actually gives. -/

namespace Ideas.Say
open Phrases Cases Ideas.Free

/-! ## As protection -/

/-- The votes it takes to pass something among `m` voters. -/
def need (m : Nat) : Nat := m / 2 + 1

theorem need_is_least (m v : Nat) : m < 2 * v ↔ need m ≤ v := by unfold need; omega

/-- Give one more person a vote, and it takes at most one more vote to turn on them. Half the
time, no more at all. -/
theorem my_vote_barely_protects (m : Nat) : need (m + 1) ≤ need m + 1 := by unfold need; omega
theorem often_not_at_all (k : Nat) : need (2*k + 1) = need (2*k) := by unfold need; omega

/-- Give a vote to a whole group of `2c` people, and it takes `c` more. -/
theorem a_groups_vote_protects (m c : Nat) : need (m + 2*c) = need m + c := by unfold need; omega

/-! So a vote protects groups, not individuals. If you think *one* person with full rights and no
vote is wronged, protection can't be your reason: it was never worth more than one vote. The
reason has to be something else, such as being counted as an equal. FLOOR, reached by elimination:
that's a value, and it needs no further fact. -/

/-! ## As influence

`Free.lean` said a bigger group makes your voice matter less. Less to whom? -/

/-- For groups of 1, 3, 5, 7, 9 and 11: the ways the others can vote that leave it up to me, and
all the ways they can vote. -/
def table : List (Nat × Nat × Nat) :=
  [0, 2, 4, 6, 8, 10].map fun m => (m + 1, tiesAmong m, 2^m)

/-- The share of votes I decide falls at every step (compared by cross-multiplying)… -/
theorem deciding_falls :
    (table.zip table.tail).all (fun ((_, a, b), (_, c, d)) => decide (c * b < a * d)) = true := by
  decide +kernel

/-- …but the share times the number of people it affects *rises* at every step. -/
theorem reach_rises :
    (table.zip table.tail).all
      (fun ((n, a, b), (n', c, d)) => decide (n * a * d < n' * c * b)) = true := by
  decide +kernel

/-! So whether size drowns out your voice depends on what the voice is for. To look after
*yourself*, it's worth less in a big group. To do good for *everyone*, it's worth more: you decide
less often, but for more people. "A say" was two ideas. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "What is a say worth?"
  area := `Areas.power
  partOf := some `Ideas.Free.record
  question := "Is a vote part of being free, or only a way of protecting it?"
  says := "One vote protects one person by at most one vote, so if one person without a vote is wronged, protection can't be why."
  steps := [
    { verdict := .follows, by_ := ``my_vote_barely_protects,
      says := "Your vote raises the number needed against you by one at most." },
    { verdict := .follows, by_ := ``a_groups_vote_protects,
      says := "A whole group's votes do protect it." },
    { verdict := .splits, by_ := ``deciding_falls,
      says := "In a bigger group you decide less often..." },
    { verdict := .splits, by_ := ``reach_rises,
      says := "...but for more people. So \"your voice matters less\" is true for looking after yourself and false for doing good." }]
  opponent := "A single vote protects more than the count shows, because politicians court groups and nobody knows which vote will matter."
  endings := [
    .value "Being counted as an equal matters in itself. It's taken up in the area about standing."]

end Ideas.Say

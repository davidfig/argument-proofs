import Arguments.Freedom.WhoKeepsTheSafeguard
import Arguments.Freedom.GettingFree

/-! A bad leader whom most people back.

The library's owner said there's hope as long as the leader can't change the voting. The real risk is that the
system is changed and the vote destroyed. -/

namespace CanTheVoteBeEnded
open Phrases Cases Governing

/-- Two places with the same vote and the same bad ruler. In one, three people will back the ruler whatever
happens. In the other they might change their minds. Only there can one of the other two tip it. -/
theorem hope_is_that_minds_can_change : alwaysOutvoted.removed = badlyRuledButCanVote.removed ∧
    ¬ CouldEverTipIt alwaysOutvoted ∧ CouldEverTipIt badlyRuledButCanVote :=
  ⟨rfl, outvoted_cant_tip, could_tip (fun _ => rfl) can_vote⟩

/-- Once the vote is ended, no lawful way is left. It's the hereditary governor's son again, and nobody's objection
counts, not even the objections of the people who backed the ruler. This follows from what "ended" means here. -/
theorem no_lawful_way_is_left {n : Nat} (l : Lasting n) (w : Fin n → Bool) (p : Fin n) :
    l.after.removed w = false ∧ ¬ VoiceCounts l.after p :=
  ⟨rfl, fun ⟨_, h⟩ => h.elim (fun h => h rfl) fun h => h rfl⟩

/-- If the same people decide both in the same way, whoever can keep the ruler in can also end the vote. People who
vote for a leader may still refuse to end the vote, and then it isn't the same. -/
theorem the_same_bar_is_no_bar {n : Nat} (l : Lasting n) (same : l.endingStopped = l.now.removed)
    (w : Fin n → Bool) (kept : l.now.removed w = false) : l.endingStopped w = false := by rw [same]; exact kept

/-- With a higher bar, the same three people can keep a bad ruler in and can't end the vote. -/
theorem losing_without_losing_the_vote : ∃ w, lostButTheVoteIsSafe.now.removed w = false ∧
    lostButTheVoteIsSafe.endingStopped w = true := ⟨fun p => decide (3 ≤ p.val), by decide, by decide⟩

/-- But the bar only works if people use it. The same two can vote against the ruler, and if one of them gives in,
the vote is ended. -/
theorem voting_against_isnt_resisting : ∃ against resist, count against = 2 ∧
    (∀ p, resist p = true → against p = true) ∧ lostButTheVoteIsSafe.now.removed against = false ∧
    lostButTheVoteIsSafe.endingStopped against = true ∧ lostButTheVoteIsSafe.endingStopped resist = false :=
  ⟨fun p => decide (3 ≤ p.val), fun p => decide (4 ≤ p.val), by decide, by decide, by decide, by decide, by decide⟩

/-- Nine people in three seats of three. A seat resists if most people in it do. -/
def seatResists (w : Fin 9 → Bool) (a b c : Fin 9) : Bool := (w a && w b) || (w a && w c) || (w b && w c)
/-- Ending the vote takes two of the three seats, so it's stopped if two seats resist. -/
def seatsStopIt (w : Fin 9 → Bool) : Bool :=
  let x := seatResists w 0 1 2; let y := seatResists w 3 4 5; let z := seatResists w 6 7 8
  (x && y) || (x && z) || (y && z)

/-- A bar that counts seats isn't one that counts people. Five of the nine resist, and two thirds of the seats
still go to ending the vote. -/
theorem two_thirds_of_seats_isnt_most_people :
    ∃ w : Fin 9 → Bool, 9 < 2 * count w ∧ seatsStopIt w = false :=
  ⟨fun p => decide (p.val = 0 ∨ p.val = 3 ∨ 6 ≤ p.val), by decide, by decide⟩

@[argument] def record : Argument where
  title := "Could the vote itself be ended?"
  area := `Areas.governing
  partOf := some `WhoKeepsTheSafeguard.record
  question := "If most people back a bad leader, what do the rest still have?"
  says := "A chance to win later, if minds can change, there's a next vote, and enough people would refuse to let it be ended."
  steps := [
    { verdict := .splits, by_ := ``hope_is_that_minds_can_change,
      says := "Losing isn't the same as being unable to win. If the people backing the leader might change their minds, a losing voter can still tip it one day." },
    { verdict := .follows, by_ := ``no_lawful_way_is_left,
      says := "That needs a next vote. Once voting is ended, no lawful way is left to remove the leader, and they have the power of the hereditary governor's bad son." },
    { verdict := .follows, by_ := ``the_same_bar_is_no_bar,
      says := "If the people who keep a leader in would also go along with ending the vote, and that's all it takes, winning once is enough to end it." },
    { verdict := .splits, by_ := ``losing_without_losing_the_vote,
      says := "If ending the vote is harder than winning it, a leader can win and still not end it." },
    { verdict := .fails, by_ := ``voting_against_isnt_resisting,
      says := "But a rule isn't enough. It only works if the people who voted against the leader also refuse to give in." },
    { verdict := .fails, by_ := ``two_thirds_of_seats_isnt_most_people,
      says := "And it depends on what the rule counts. Two thirds of the seats can be won against the wishes of most people." },
    { verdict := .undecided, by_ := ``Governing.most_could_end_open,
      says := "Whether it's a wrong that half the people could end the vote is open. Some steady democracies let a bare majority change how people vote." }]
  opponent := "A high bar protects bad rules as well as good ones. Where some people were refused the vote, the same bar made it harder to let them in."
  endings := [
    .fact "What makes a leader obey the bar? Germany's needed two thirds in 1933, and it was met with opponents jailed and others giving in.",
    .value "How few people should be able to save the vote: half, a third, a quarter?",
    .value "When no lawful way is left, what may people do? Dictators have fallen without a vote, as in the Philippines in 1986. GettingFree.record asks what force is fair.",
    .meaning "What counts as ending the vote? It can be hollowed out while elections still happen: who may vote, how districts are drawn, who counts.",
    .model "Here the vote is either whole or gone, and people never die, grow up or move in. A losing side can also start to win because the country changed."]
  adds := [`Cases.rulerCouldEndTheVote, `Cases.mostCouldEndTheVote, `Cases.lostButTheVoteIsSafe,
    `Phrases.TheVoteWouldSurvive]
  stage := .challenged

end CanTheVoteBeEnded

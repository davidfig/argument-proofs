import Arguments.Areas.Governing.Vote.Phrases
import Arguments.Areas.Governing.Say.Claims
import Arguments.Core.Settings

/-! What the library holds about one thing in dispute, with an open question for each place it can't yet decide. -/

/-- What's in dispute: when people can object that their vote could be ended. -/
structure Governing.VoteComplaint where
  /-- People here can object that their vote could be ended. -/
  complaintThatTheVoteCouldEnd : {n : Nat} → Lasting n → Prop

namespace Governing
open Phrases Cases

/-- People can object to a ruler who could end the vote, even if they haven't. -/
@[claim] def RulerCouldEndTheVote (c : VoteComplaint) : Prop := c.complaintThatTheVoteCouldEnd rulerCouldEndTheVote

/-- Losing, when the vote is safe, isn't this wrong. -/
@[claim] def LostButTheVoteIsSafe (c : VoteComplaint) : Prop := ¬ c.complaintThatTheVoteCouldEnd lostButTheVoteIsSafe

/-- OPEN: can people object if half of them would be enough to end the vote? -/
@[open_question] def MostCouldEndTheVote (c : VoteComplaint) : Prop := c.complaintThatTheVoteCouldEnd mostCouldEndTheVote

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- How few people must be able to save the vote: half at 0, a third at 1, a quarter at 2 or more. -/
@[knob] def howFewCanSaveIt : Knob := ⟨decl_name%⟩

@[meaning] def voteComplaints (s : Settings) : VoteComplaint where
  complaintThatTheVoteCouldEnd l := ¬ ABadRulerWouldGo l.now ∨ ¬ TheVoteWouldSurvive l (2 + min (s.num howFewCanSaveIt) 2)

theorem could_end (s : Settings) : RulerCouldEndTheVote (voteComplaints s) := .inr fun h => by
  have five : count (fun _ : Fin 5 => true) = 5 := by decide
  exact absurd (h (fun _ => true) (by rw [five]; omega)) (by simp [rulerCouldEndTheVote, nothingRemovesThem])

theorem vote_is_safe (m : Nat) (h2 : m ≤ 2) : TheVoteWouldSurvive lostButTheVoteIsSafe (2 + m) := fun w h => by
  refine decide_eq_true ?_
  match m, h2 with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega

theorem lost_but_safe (s : Settings) : LostButTheVoteIsSafe (voteComplaints s) := fun h =>
  h.elim (fun h => h most_go) fun h => h (vote_is_safe _ (Nat.min_le_right _ _))

theorem most_could_end_open : (∃ s, MostCouldEndTheVote (voteComplaints s)) ∧ ∃ s, ¬ MostCouldEndTheVote (voteComplaints s) :=
  ⟨⟨(Settings.none.set howFewCanSaveIt 1), .inr fun h => absurd (h (fun p => decide (3 ≤ p.val)) (by decide)) (by decide)⟩,
   ⟨(Settings.none.set howFewCanSaveIt 0), fun h => h.elim (fun h => h most_go) fun h => h fun w (hw : 5 ≤ 2 * count w) =>
     decide_eq_true (by omega)⟩⟩

end Governing

import Arguments.Areas.Governing.Account.Phrases
import Arguments.Core.Settings

/-! What the library holds about one thing in dispute: who can object that their ruler answers to nobody. -/

/-- What's in dispute: when people can object that their ruler can't be called to account. -/
structure Governing.AccountComplaint where
  /-- People can object that, if the ruler ruled badly, nothing would come of it. -/
  complaintThatNobodyWouldAct : {n : Nat} → Regime n → Prop

namespace Governing
open Phrases Cases

/-- No complaint where everyone would hear and could vote them out. -/
@[claim] def HeardAndVotedOut (c : AccountComplaint) : Prop :=
  ¬ c.complaintThatNobodyWouldAct votedOutAndEveryoneHears

/-- A complaint where the vote is there and nobody would hear. -/
@[claim] def NobodyHears (c : AccountComplaint) : Prop := c.complaintThatNobodyWouldAct votedOutButNobodyHears

/-- A complaint where everyone would hear, each alone. -/
@[claim] def EachHearsAlone (c : AccountComplaint) : Prop := c.complaintThatNobodyWouldAct everyoneHearsAlone

/-- No complaint where three of five would hear and the vote needs only most. -/
@[claim] def ThreeOfFiveHear (c : AccountComplaint) : Prop := ¬ c.complaintThatNobodyWouldAct threeOfFiveHear

@[meaning] def accountComplaints (_ : Settings) : AccountComplaint where
  complaintThatNobodyWouldAct g := ¬ CalledToAccount g

theorem heard_and_voted_out' (s : Settings) : HeardAndVotedOut (accountComplaints s) :=
  fun h => h heard_and_voted_out

theorem nobody_hears (s : Settings) : NobodyHears (accountComplaints s) := paper_is_not_enough.2

theorem each_hears_alone (s : Settings) : EachHearsAlone (accountComplaints s) := knowing_alone_is_not_enough.2

theorem three_of_five_hear (s : Settings) : ThreeOfFiveHear (accountComplaints s) :=
  fun h => h (by decide)

end Governing

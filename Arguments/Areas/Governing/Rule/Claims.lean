import Arguments.Areas.Governing.Rule.Phrases
import Arguments.Core.Settings

/-! What the library holds about one thing in dispute, with an open question for each place it can't yet decide. -/

/-- What's in dispute: who can object to how they're ruled. -/
structure Governing.RuleComplaint where
  /-- This person can object to the fact that this could be done to them, given who could stop it. -/
  complaintAboutRule : {n : Nat} → Ruled n → Prop

namespace Governing
open Phrases Cases

/-- A slave whose owner answers to nobody has a complaint. -/
@[claim] def OwnedOutright (c : RuleComplaint) : Prop := c.complaintAboutRule ownedOutright

/-- It doesn't help the slave that the overseer answers to somebody else. -/
@[claim] def SlaveUnderAnOverseer (c : RuleComplaint) : Prop := c.complaintAboutRule underAnOverseer

/-- A vote doesn't make it all right that you could be made a slave. -/
@[claim] def VotedIntoSlavery (c : RuleComplaint) : Prop := c.complaintAboutRule couldBeVotedIntoSlavery

/-- A ban that covers everyone can still wrong the few people it's aimed at. -/
@[claim] def FaithBanned (c : RuleComplaint) : Prop := c.complaintAboutRule theirFaithCouldBeBanned

/-- A right that depends on the majority's own judge is no protection. -/
@[claim] def MajoritysJudge (c : RuleComplaint) : Prop := c.complaintAboutRule theirJudgeDecides

/-- Someone who can stop their own life being taken over has nothing to object to there. -/
@[claim] def CourtTheyCanUse (c : RuleComplaint) : Prop := ¬ c.complaintAboutRule aCourtThatNeverFails

/-- A slave owner can't object that their slaves could be freed. -/
@[claim] def OwnersLosingSlaves (c : RuleComplaint) : Prop := ¬ c.complaintAboutRule slaveOwnerOutvoted

/-- Someone jailed by a fair legal system can't complain about how they're ruled. -/
@[claim] def JailedByAFairLaw (c : RuleComplaint) : Prop := ¬ c.complaintAboutRule jailedByAFairLaw

/-- Where speaking out gets you jailed, people have a complaint. -/
@[claim] def JailedForSpeaking (c : RuleComplaint) : Prop := c.complaintAboutRule jailedForSpeaking

/-- And where critics are framed. -/
@[claim] def CriticsAreFramed (c : RuleComplaint) : Prop := c.complaintAboutRule criticsAreFramed

/-- And where only critics pay for what others get away with, even if they did it. -/
@[claim] def CriticsAreSingledOut (c : RuleComplaint) : Prop := c.complaintAboutRule criticsAreSingledOut

/-- "They were guilty": if a system only ever jails people who did wrong, nobody has a complaint about it. -/
@[contested] def GuiltIsEnough (c : RuleComplaint) : Prop := ∀ {n : Nat} (r : Ruled n) j,
  r.act.through = some j → OnlyJailsFor clearWrongs j → ¬ c.complaintAboutRule r

theorem only_the_guilty : OnlyJailsFor clearWrongs singlesOutCritics := fun d c h => by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

@[clash] theorem guilt_isnt_enough (c : RuleComplaint) (guilt : GuiltIsEnough c) (singled : CriticsAreSingledOut c) :
    False := guilt criticsAreSingledOut _ rfl only_the_guilty singled

/-- "It's the law, and critics are treated like anyone else": if that's so, nobody has a complaint. -/
@[contested] def AlikeIsEnough (c : RuleComplaint) : Prop := ∀ {n : Nat} (r : Ruled n) j,
  r.act.through = some j → WhoTheyAreMakesNoDifference j → ¬ c.complaintAboutRule r

@[clash] theorem alike_isnt_enough (c : RuleComplaint) (alike : AlikeIsEnough c) (speaking : JailedForSpeaking c) :
    False := alike jailedForSpeaking _ rfl (fun _ => rfl) speaking

/-- Where you can be jailed for getting free with no more force than it took, people have a complaint. -/
@[claim] def JailedForFightingBack (c : RuleComplaint) : Prop := c.complaintAboutRule jailedForFightingBack

/-- OPEN: can people be jailed for not paying their share? -/
@[open_question] def JailedForNotPaying (c : RuleComplaint) : Prop := c.complaintAboutRule jailedForNotPaying

/-- "My objection has to be enough": if your own affairs can be taken over against your will, you have
a complaint, whatever the reason. The first version of this argument ended here. -/
@[contested] def MyObjectionMustBeEnough (c : RuleComplaint) : Prop :=
  ∀ {n : Nat} (r : Ruled n), r.act.takesOwn r.person = true → ¬ WhoeverLosesTheirOwnCouldStopIt r →
    c.complaintAboutRule r

/-- "You had a vote": if your objection can decide it, you can't complain about how you're ruled. -/
@[contested] def AVoteIsEnough (c : RuleComplaint) : Prop :=
  ∀ {n : Nat} (r : Ruled n), TheirObjectionCanDecide r → ¬ c.complaintAboutRule r

/-- "It's the same law for everyone": if it binds everyone, nobody can complain about it. -/
@[contested] def SameLawIsEnough (c : RuleComplaint) : Prop :=
  ∀ {n : Nat} (r : Ruled n), TheSameRuleBindsEveryone r → ¬ c.complaintAboutRule r

/-- "Every minority needs a veto": if something costs you, and those it costs couldn't stop it, you
have a complaint. -/
@[contested] def EveryLosingGroupNeedsAVeto (c : RuleComplaint) : Prop :=
  ∀ {n : Nat} (r : Ruled n), r.act.costs r.person = true → ¬ ThoseItCostsCouldStopIt r →
    c.complaintAboutRule r

theorem each_vote_can_decide : TheirObjectionCanDecide couldBeVotedIntoSlavery :=
  ⟨fun p => decide (2 ≤ p.val), by decide, by decide, by decide⟩

@[clash] theorem a_vote_isnt_enough (c : RuleComplaint) (vote : AVoteIsEnough c) (slavery : VotedIntoSlavery c) :
    False := vote _ each_vote_can_decide slavery

@[clash] theorem same_law_isnt_enough (c : RuleComplaint) (same : SameLawIsEnough c) (faith : FaithBanned c) :
    False := same theirFaithCouldBeBanned (fun _ => rfl) faith

@[clash] theorem a_veto_protects_owners (c : RuleComplaint) (veto : EveryLosingGroupNeedsAVeto c)
    (owners : OwnersLosingSlaves c) : False :=
  owners (veto slaveOwnerOutvoted (by decide) (by unfold ThoseItCostsCouldStopIt; decide))

theorem the_robber_cant_stop_it : ¬ WhoeverLosesTheirOwnCouldStopIt jailedByAFairLaw := fun h =>
  absurd (h 4 (by decide) justTheFifth (by decide)) (by decide)

@[clash] theorem jail_isnt_slavery (c : RuleComplaint) (mine : MyObjectionMustBeEnough c)
    (robber : JailedByAFairLaw c) : False :=
  robber (mine jailedByAFairLaw (by decide) the_robber_cant_stop_it)

/-- OPEN: can someone who did nothing wrong be kept at home to protect others? -/
@[open_question] def KeptHomeWhenIll (c : RuleComplaint) : Prop := c.complaintAboutRule keptHomeWhenIll

/-- Someone who gets nothing from what everyone shares has a complaint, though their own life is safe. -/
@[claim] def ShutOut (c : RuleComplaint) : Prop := c.complaintAboutRule shutOutOfEverythingShared

/-- Losing now and then is no complaint. -/
@[claim] def LosesNowAndThen (c : RuleComplaint) : Prop := ¬ c.complaintAboutRule losesNowAndThen

/-- "Your rights are safe, so what's the problem?": if nobody can take over anyone's own life, nobody
has a complaint about how they're ruled. -/
@[contested] def SafeRightsAreEnough (c : RuleComplaint) : Prop :=
  ∀ {n : Nat} (r : Ruled n), NobodysOwnCanBeTakenExceptByFairLaw r → ¬ c.complaintAboutRule r

@[clash] theorem safe_and_still_shut_out (c : RuleComplaint) (safe : SafeRightsAreEnough c) (out : ShutOut c) :
    False := safe shutOutOfEverythingShared (.inr fun _ own => absurd (show false = true from own) (by decide)) out

/-- OPEN: does someone who gets one thing in ten have a complaint? -/
@[open_question] def LeftTheWorstTenth (c : RuleComplaint) : Prop := c.complaintAboutRule leftTheWorstTenth

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- How many tenths of what's shared you can be left with and still count as shut out. -/
@[knob] def tooLittle : Knob := ⟨decl_name%⟩
/-- Whether being a danger to others, through no fault of yours, is reason enough to take over your affairs. -/
@[knob] def dangerIsEnough : Knob := ⟨decl_name%⟩
/-- Whether you can be jailed for not paying your share. -/
@[knob] def notPayingIsAWrong : Knob := ⟨decl_name%⟩

/-- What people may be jailed for, once the open questions are settled. -/
def wrongs (s : Settings) : Deed → Bool
  | .keptBackTheirShare => (s.yes notPayingIsAWrong)
  | d => clearWrongs d

@[meaning] def ruleComplaints (s : Settings) : RuleComplaint where
  complaintAboutRule r :=
    (r.act.takesOwn r.person = true ∧ ¬ DoneByFairLaw r (wrongs s) ∧
      ¬ ((s.yes dangerIsEnough) = true ∧ r.act.endangers r.person = true) ∧
      ∃ w, w r.person = true ∧ r.stops r.act w = false) ∨
    (0 < r.act.shared ∧ r.act.shared * (10 - min (s.num tooLittle) 8) ≤ 10 * r.act.keptFrom r.person)

/-- Someone kept from nothing isn't shut out, wherever the line is drawn. -/
theorem full_share (s : Settings) {n : Nat} {r : Ruled n} (one : r.act.shared = 1)
    (kept : r.act.keptFrom r.person = 0) :
    ¬ (0 < r.act.shared ∧ r.act.shared * (10 - min (s.num tooLittle) 8) ≤ 10 * r.act.keptFrom r.person) := by
  rw [one, kept]; omega

/-- Nothing done outside any legal system is done by a fair one. -/
theorem no_law {n : Nat} {r : Ruled n} {l : Deed → Bool} (none : r.act.through = .none) :
    ¬ DoneByFairLaw r l := fun ⟨_, e, _⟩ => by rw [none] at e; exact absurd e (by simp)

/-- Being jailed by a system that isn't fair is a complaint, if you couldn't stop it. -/
theorem unfair (s : Settings) (j : Justice) (bad : ¬ FairLaw (wrongs s) j) :
    (ruleComplaints s).complaintAboutRule ⟨jailing j, stoppedByMost, 4⟩ :=
  .inl ⟨rfl, fun ⟨_, e, f⟩ => bad (by cases e; exact f), fun h => absurd h.2 (by simp [jailing]), justTheFifth, rfl,
    show decide (5 < 2 * count justTheFifth) = false by decide⟩

/-- Being jailed by a fair one isn't. -/
theorem fair (s : Settings) (j : Justice) (good : FairLaw (wrongs s) j) :
    ¬ (ruleComplaints s).complaintAboutRule ⟨jailing j, stoppedByMost, 4⟩ := fun h => by
  rcases h with h | h
  · exact h.2.1 ⟨j, rfl, good⟩
  · exact full_share s rfl rfl h

theorem outright (s : Settings) : OwnedOutright (ruleComplaints s) :=
  .inl ⟨rfl, no_law rfl, fun h => absurd h.2 (by decide), theMinority, rfl, rfl⟩

theorem overseer (s : Settings) : SlaveUnderAnOverseer (ruleComplaints s) :=
  .inl ⟨rfl, no_law rfl, fun h => absurd h.2 (by decide), theMinority, rfl, by decide⟩

theorem slavery (s : Settings) : VotedIntoSlavery (ruleComplaints s) :=
  .inl ⟨rfl, no_law rfl, fun h => absurd h.2 (by decide), theMinority, rfl, by decide⟩

theorem faith (s : Settings) : FaithBanned (ruleComplaints s) :=
  .inl ⟨rfl, no_law rfl, fun h => absurd h.2 (by decide), theMinority, rfl, by decide⟩

theorem judge (s : Settings) : MajoritysJudge (ruleComplaints s) :=
  .inl ⟨rfl, no_law rfl, fun h => absurd h.2 (by decide), theMinority, rfl, by decide⟩

/-- Whoever loses their own affairs can use the court. -/
theorem court_hears {a : Act 5} {w : Fin 5 → Bool} {p : Fin 5} (own : a.takesOwn p = true)
    (objects : w p = true) : courtNobodyCanOverride a w = true := by
  unfold courtNobodyCanOverride
  rw [Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨p, List.mem_finRange p, by simp [own, objects]⟩)

theorem court (s : Settings) : CourtTheyCanUse (ruleComplaints s) := fun h => by
  rcases h with ⟨own, _, _, w, objects, passes⟩ | h
  · exact absurd ((court_hears own objects).symm.trans passes) (by decide)
  · exact full_share s rfl rfl h

theorem owners (s : Settings) : OwnersLosingSlaves (ruleComplaints s) := fun h => by
  rcases h with h | h
  · exact absurd h.1 (by decide)
  · exact full_share s rfl rfl h

theorem jailed_fairly (s : Settings) : JailedByAFairLaw (ruleComplaints s) :=
  fair s _ ⟨fun d c h => by cases c <;> cases d <;> first | rfl | exact absurd h (by decide), fun _ => rfl⟩

theorem speaking (s : Settings) : JailedForSpeaking (ruleComplaints s) :=
  unfair s _ fun f => absurd (f.1 .spokeOut false rfl) (by simp [wrongs, clearWrongs])

theorem framed (s : Settings) : CriticsAreFramed (ruleComplaints s) :=
  unfair s _ fun f => absurd (f.1 .nothing true rfl) (by simp [wrongs, clearWrongs])

theorem singled_out (s : Settings) : CriticsAreSingledOut (ruleComplaints s) :=
  unfair s _ fun f => absurd (f.2 .tookFromOthers) (by decide)

theorem shut_out (s : Settings) : ShutOut (ruleComplaints s) := .inr ⟨by decide, by
  show 10 * (10 - min (s.num tooLittle) 8) ≤ 10 * 10; omega⟩

theorem now_and_then (s : Settings) : LosesNowAndThen (ruleComplaints s) := fun h => by
  rcases h with h | h
  · exact absurd h.1 (by decide)
  · have : 10 * (10 - min (s.num tooLittle) 8) ≤ 10 * 1 := h.2
    omega

theorem fighting_back (s : Settings) : JailedForFightingBack (ruleComplaints s) :=
  unfair s _ fun f => absurd (f.1 .foughtBack false rfl) (by simp [wrongs, clearWrongs])

theorem not_paying_open :
    (∃ s, JailedForNotPaying (ruleComplaints s)) ∧ ∃ s, ¬ JailedForNotPaying (ruleComplaints s) :=
  ⟨⟨Settings.none, unfair _ _ fun f => absurd (f.1 .keptBackTheirShare false rfl) (by decide)⟩,
   ⟨(Settings.none.set notPayingIsAWrong 1), fair _ _ ⟨fun d c h => by
      cases c <;> cases d <;> first | rfl | exact absurd h (by decide), fun _ => rfl⟩⟩⟩

theorem ill_open : (∃ s, KeptHomeWhenIll (ruleComplaints s)) ∧ ∃ s, ¬ KeptHomeWhenIll (ruleComplaints s) :=
  ⟨⟨Settings.none, .inl ⟨by decide, no_law rfl, fun h => absurd h.1 (by decide),
      justTheFifth, by decide, by decide⟩⟩,
   ⟨(Settings.none.set dangerIsEnough 1), fun h => by
    rcases h with h | h
    · exact h.2.2.1 ⟨rfl, by decide⟩
    · exact full_share (Settings.none.set dangerIsEnough 1) rfl rfl h⟩⟩

theorem worst_tenth_open :
    (∃ s, LeftTheWorstTenth (ruleComplaints s)) ∧ ∃ s, ¬ LeftTheWorstTenth (ruleComplaints s) :=
  ⟨⟨(Settings.none.set tooLittle 1), .inr (by decide)⟩, ⟨Settings.none, fun h => by
    rcases h with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.2 (by decide)⟩⟩

end Governing

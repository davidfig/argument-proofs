import Arguments.Areas.Governing.Rule.Claims
import Arguments.Areas.Governing.Escape.Claims
import Arguments.Areas.Governing.Vote.Claims
import Arguments.Core.Record

/-! Every phrase for "answerable" tried on every case, by going through all 32 ways five people can object. -/

namespace Governing
open Phrases Cases

def objectors (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem every_objection (P : (Fin 5 → Bool) → Prop) :
    (∀ w, P w) ↔ ∀ a b c d e, P (objectors a b c d e) := by
  refine ⟨fun h _ _ _ _ _ => h _, fun h w => ?_⟩
  have e : w = objectors (w 0) (w 1) (w 2) (w 3) (w 4) := by
    funext p
    match p with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  rw [e]; exact h _ _ _ _ _

instance everyWay {P : (Fin 5 → Bool) → Prop} [DecidablePred P] : Decidable (∀ w, P w) :=
  decidable_of_iff _ (every_objection P).symm
instance someWay {P : (Fin 5 → Bool) → Prop} [DecidablePred P] : Decidable (∃ w, P w) :=
  decidable_of_iff (¬ ∀ w, ¬ P w) ⟨fun h => Classical.byContradiction fun c => h fun w p => c ⟨w, p⟩,
    fun ⟨w, p⟩ h => h w p⟩

instance (r : Ruled 5) : Decidable (SomebodyCouldStopThem r) := by unfold SomebodyCouldStopThem; infer_instance
instance (r : Ruled 5) : Decidable (TheirObjectionCanDecide r) := by unfold TheirObjectionCanDecide; infer_instance
instance (r : Ruled 5) : Decidable (ThoseItCostsCouldStopIt r) := by unfold ThoseItCostsCouldStopIt; infer_instance
instance (r : Ruled 5) : Decidable (TheSameRuleBindsEveryone r) := by unfold TheSameRuleBindsEveryone; infer_instance
instance (r : Ruled 5) : Decidable (WhoeverLosesTheirOwnCouldStopIt r) := by
  unfold WhoeverLosesTheirOwnCouldStopIt; infer_instance

instance {P : Deed → Prop} [DecidablePred P] : Decidable (∀ d, P d) :=
  decidable_of_iff (P .nothing ∧ P .spokeOut ∧ P .tookFromOthers ∧ P .riskedOthers ∧
    P .keptBackTheirShare ∧ P .foughtBack)
    ⟨fun ⟨a, b, c, d, e, f⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _, h _, h _, h _⟩⟩
instance {P : Bool → Prop} [DecidablePred P] : Decidable (∀ b, P b) :=
  decidable_of_iff (P true ∧ P false) ⟨fun ⟨a, b⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _⟩⟩
instance (l : Deed → Bool) (j : Justice) : Decidable (OnlyJailsFor l j) := by unfold OnlyJailsFor; infer_instance
instance (j : Justice) : Decidable (WhoTheyAreMakesNoDifference j) := by
  unfold WhoTheyAreMakesNoDifference; infer_instance
instance (l : Deed → Bool) (j : Justice) : Decidable (FairLaw l j) := by unfold FairLaw; infer_instance
instance (r : Ruled 5) (l : Deed → Bool) : Decidable (DoneByFairLaw r l) :=
  match e : r.act.through with
  | none => isFalse (no_law e)
  | some j => decidable_of_iff (FairLaw l j) ⟨fun f => ⟨j, e, f⟩, fun ⟨_, e', f⟩ => by
      rw [e] at e'; cases e'; exact f⟩
instance (r : Ruled 5) : Decidable (NobodysOwnCanBeTakenExceptByFairLaw r) := by
  unfold NobodysOwnCanBeTakenExceptByFairLaw; infer_instance

instance (r : Ruled 5) : Decidable (ShutOutOfWhatIsShared r) := by unfold ShutOutOfWhatIsShared; infer_instance

def ruled : List (Lean.Name × Ruled 5) := [(``ownedOutright, ownedOutright), (``underAnOverseer, underAnOverseer),
  (``couldBeVotedIntoSlavery, couldBeVotedIntoSlavery), (``theirFaithCouldBeBanned, theirFaithCouldBeBanned),
  (``theirJudgeDecides, theirJudgeDecides), (``aCourtThatNeverFails, aCourtThatNeverFails),
  (``slaveOwnerOutvoted, slaveOwnerOutvoted), (``jailedByAFairLaw, jailedByAFairLaw), (``jailedForSpeaking, jailedForSpeaking),
  (``criticsAreFramed, criticsAreFramed), (``criticsAreSingledOut, criticsAreSingledOut),
  (``jailedForFightingBack, jailedForFightingBack), (``jailedForNotPaying, jailedForNotPaying),
  (``keptHomeWhenIll, keptHomeWhenIll), (``shutOutOfEverythingShared, shutOutOfEverythingShared),
  (``losesNowAndThen, losesNowAndThen), (``leftTheWorstTenth, leftTheWorstTenth)]

def tryEach (P : Ruled 5 → Prop) [DecidablePred P] : List (Option Bool) :=
  ruled.map fun r => some (decide (P r.2))

@[table] def answerableTable : Table where
  cases := ruled.map (·.1)
  rows := [(``SomebodyCouldStopThem, tryEach SomebodyCouldStopThem),
    (``TheirObjectionCanDecide, tryEach TheirObjectionCanDecide),
    (``ThoseItCostsCouldStopIt, tryEach ThoseItCostsCouldStopIt),
    (``TheSameRuleBindsEveryone, tryEach TheSameRuleBindsEveryone),
    (``WhoeverLosesTheirOwnCouldStopIt, tryEach WhoeverLosesTheirOwnCouldStopIt),
    (``NobodysOwnCanBeTakenExceptByFairLaw, tryEach NobodysOwnCanBeTakenExceptByFairLaw)]

@[table] def excludedTable : Table where
  cases := ruled.map (·.1)
  rows := [(``ShutOutOfWhatIsShared, tryEach ShutOutOfWhatIsShared)]

instance (e : Escape 5) : Decidable (OnlyTheirHolders e) := by unfold OnlyTheirHolders; infer_instance
instance (e : Escape 5) : Decidable (EachOneWasNeeded e) := by unfold EachOneWasNeeded; infer_instance
instance (e : Escape 5) : Decidable (NoWayKilledFewer e) := by unfold NoWayKilledFewer; infer_instance

instance (e : Escape 5) : Decidable (NothingWouldHaveFreedThem e) := by
  unfold NothingWouldHaveFreedThem; infer_instance

def escapes : List (Lean.Name × Escape 5) := [(``killedTheOneAtTheDoor, killedTheOneAtTheDoor),
  (``killedABystander, killedABystander), (``killedThemAllAnyway, killedThemAllAnyway),
  (``killedThemAllAndHadTo, killedThemAllAndHadTo), (``robberKilledAGuard, robberKilledAGuard),
  (``tookTheFrontDoor, tookTheFrontDoor), (``killedWithNoHope, killedWithNoHope)]

@[table] def escapeTable : Table where
  cases := escapes.map (·.1)
  rows := [(``OnlyTheirHolders, escapes.map fun e => some (decide (OnlyTheirHolders e.2))),
    (``EachOneWasNeeded, escapes.map fun e => some (decide (EachOneWasNeeded e.2))),
    (``NoWayKilledFewer, escapes.map fun e => some (decide (NoWayKilledFewer e.2))),
    (``NothingWouldHaveFreedThem, escapes.map fun e => some (decide (NothingWouldHaveFreedThem e.2)))]

def systems : List (Lean.Name × Justice) := [(``jailedByAFairLaw, jailsWrongdoers),
  (``jailedForSpeaking, jailsSpeech), (``criticsAreFramed, framesCritics),
  (``criticsAreSingledOut, singlesOutCritics), (``jailedForFightingBack, jailsResisters),
  (``jailedForNotPaying, jailsTaxCheats)]

@[table] def justTable : Table where
  cases := systems.map (·.1)
  rows := [(``OnlyJailsFor, systems.map fun s => some (decide (OnlyJailsFor clearWrongs s.2))),
    (``WhoTheyAreMakesNoDifference, systems.map fun s => some (decide (WhoTheyAreMakesNoDifference s.2))),
    (``FairLaw, systems.map fun s => some (decide (FairLaw clearWrongs s.2)))]

/-! Whose voice counts is asked over every way five people can object. -/

instance {P : Fin 5 → Prop} [DecidablePred P] : Decidable (∃ v, P v) :=
  decidable_of_iff (¬ ∀ v, ¬ P v) ⟨fun h => Classical.byContradiction fun c => h fun v p => c ⟨v, p⟩,
    fun ⟨v, p⟩ h => h v p⟩
instance (g : Regime 5) (w : Fin 5 → Bool) (p : Fin 5) : Decidable (Tips g w p) := by unfold Tips; infer_instance
instance (g : Regime 5) : Decidable (CouldEverTipIt g) := by unfold CouldEverTipIt; infer_instance
instance (g : Regime 5) (p : Fin 5) : Decidable (VoiceCounts g p) := by unfold VoiceCounts; infer_instance
instance (g : Regime 5) : Decidable (RuledWellNow g) := by unfold RuledWellNow; infer_instance
instance (g : Regime 5) : Decidable (ABadRulerWouldGo g) := by unfold ABadRulerWouldGo; infer_instance
instance (g : Regime 5) : Decidable (HasASayInWhoRules g) := by unfold HasASayInWhoRules; infer_instance
instance (g : Regime 5) : Decidable (LeftOutOfASayOthersHave g) := by unfold LeftOutOfASayOthersHave; infer_instance

def regimes : List (Lean.Name × Regime 5) := [(``goodHereditaryGovernor, goodHereditaryGovernor),
  (``theBadSon, theBadSon), (``badRulerWithOneFriend, badRulerWithOneFriend),
  (``visitorUnderTheBadSon, visitorUnderTheBadSon), (``badlyRuledButCanVote, badlyRuledButCanVote), (``refusedTheVote, refusedTheVote),
  (``touristWithNoVote, touristWithNoVote), (``tooYoungToVote, tooYoungToVote), (``voteAtAPrice, voteAtAPrice),
  (``protectedByACouncil, protectedByACouncil), (``electedCouncil, electedCouncil),
  (``alwaysOutvoted, alwaysOutvoted), (``governorsGoOnTime, governorsGoOnTime)]

@[table] def sayTable : Table where
  cases := regimes.map (·.1)
  rows := [(``RuledWellNow, regimes.map fun g => some (decide (RuledWellNow g.2))),
    (``ABadRulerWouldGo, regimes.map fun g => some (decide (ABadRulerWouldGo g.2))),
    (``HasASayInWhoRules, regimes.map fun g => some (decide (HasASayInWhoRules g.2))),
    (``CouldEverTipIt, regimes.map fun g => some (decide (CouldEverTipIt g.2))),
    (``LeftOutOfASayOthersHave, regimes.map fun g => some (decide (LeftOutOfASayOthersHave g.2)))]

instance (l : Lasting 5) (m : Nat) : Decidable (TheVoteWouldSurvive l m) := by unfold TheVoteWouldSurvive; infer_instance

def lastings : List (Lean.Name × Lasting 5) := [(``rulerCouldEndTheVote, rulerCouldEndTheVote),
  (``mostCouldEndTheVote, mostCouldEndTheVote), (``lostButTheVoteIsSafe, lostButTheVoteIsSafe)]

@[table] def nextVoteTable : Table where
  cases := lastings.map (·.1)
  rows := [(``TheVoteWouldSurvive, lastings.map fun l => some (decide (TheVoteWouldSurvive l.2 3)))]

end Governing

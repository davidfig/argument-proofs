import Arguments.Freedom.Answering

/-! Political prisoners, tried on the line from `Answering.lean`.

David's objection: some people in jail are political prisoners, and may fail the test. The test was then
"unless you took from others first, under a rule that binds everyone". It looked at one prisoner and
asked what they had done. That needs the truth, which the people holding them get to tell. It also let
through a prisoner who's guilty and only jailed for being a critic, and it called a drunk driver wronged.

So this asks about the system instead: who would it jail? -/

namespace Prisoners
open Phrases Cases Governing

/-! ## The four kinds -/

/-- Jailed for speaking: the law treats critics like anyone else, and still jails people who took from nobody. -/
theorem jailed_for_speaking : WhoTheyAreMakesNoDifference jailsSpeech ∧ ¬ OnlyJailsFor clearWrongs jailsSpeech :=
  ⟨fun _ => rfl, fun h => absurd (h .spokeOut false rfl) (by decide)⟩

/-- Framed: a critic who did nothing is jailed, and someone else who did nothing isn't. -/
theorem framed : framesCritics .nothing true = true ∧ framesCritics .nothing false = false := by decide

/-- Singled out: only the guilty are ever jailed, and the system still isn't fair. -/
theorem guilty_and_singled_out : OnlyJailsFor clearWrongs singlesOutCritics ∧
    ¬ WhoTheyAreMakesNoDifference singlesOutCritics :=
  ⟨only_the_guilty, fun h => absurd (h .tookFromOthers) (by decide)⟩

/-! ## You don't have to know who's guilty -/

/-- Two systems jail the same guilty critic, and one is fair and the other isn't. This doesn't argue for judging
the system and not the prisoner. It shows what you'd miss by looking only at the prisoner. -/
theorem same_prisoner_different_system :
    jailsWrongdoers .tookFromOthers true = singlesOutCritics .tookFromOthers true ∧
    FairLaw clearWrongs jailsWrongdoers ∧ ¬ FairLaw clearWrongs singlesOutCritics :=
  ⟨rfl, ⟨fun d c h => by cases c <;> cases d <;> first | rfl | exact absurd h (by decide), fun _ => rfl⟩,
    fun f => guilty_and_singled_out.2 f.2⟩

/-- The library already holds that critics who live under these two systems have a complaint, whether the system
jails them for nothing or only for what they did. It's a complaint about the system. A guilty one may have none
about being jailed, and the people hurt by those let off may have one too. The model can't say either. -/
theorem critics_under_either_can_complain (s : Settings) : CriticsAreFramed (ruleComplaints s) ∧
    CriticsAreSingledOut (ruleComplaints s) :=
  ⟨Governing.framed s, singled_out s⟩

/-! ## What it doesn't settle -/

/-- If the people in charge choose the list, any system at all is one that only jails for what's on it. So
"it only jails criminals" says nothing until you say what may be a crime. -/
theorem choose_the_list_and_every_system_passes (j : Justice) : ∃ list, OnlyJailsFor list j :=
  ⟨fun _ => true, fun _ _ _ => rfl⟩

@[argument] def record : Argument where
  title := "Political prisoners"
  area := `Areas.governing
  partOf := some `Answering.record
  question := "What tells a political prisoner from a robber?"
  says := "Not what the prisoner did. It's whether the system would let an innocent critic go, and would treat a guilty one like anyone else."
  steps := [
    { verdict := .follows, by_ := ``jailed_for_speaking,
      says := "Some are jailed for speaking. The law may treat everyone alike, and still jail people who hurt nobody." },
    { verdict := .follows, by_ := ``framed,
      says := "Some are framed: critics are jailed for things they didn't do." },
    { verdict := .breaks, by_ := ``guilty_and_singled_out,
      says := "And some are guilty, but only critics are jailed for it. The earlier line missed them, because it only asked whether they'd done something." },
    { verdict := .follows, by_ := ``same_prisoner_different_system,
      says := "Looking only at the prisoner misses that. The same guilty critic can be in jail under a fair system or an unfair one." },
    { verdict := .follows, by_ := ``critics_under_either_can_complain,
      says := "Critics who live under a system like that have a complaint about it, even if they're guilty of something." },
    { verdict := .fails, by_ := ``choose_the_list_and_every_system_passes,
      says := "\"It only jails criminals\" says nothing, because whoever decides what's a crime can make it true of any system." },
    { verdict := .follows, by_ := ``Governing.fighting_back,
      says := "A system that jails people for getting free, with no more force than it took, isn't fair either." },
    { verdict := .undecided, by_ := ``Governing.not_paying_open,
      says := "So is jail for something that hurts nobody in particular, like not paying taxes." }]
  opponent := "Nobody can see what a system would have done. You only see who it did jail, and every government says its courts would free the innocent."
  endings := [
    .value "How many innocent people can a court jail by mistake and still be fair? The test here allows none, so no real court passes.",
    .fact "What can outsiders see that shows how a system treats critics? Open trials, independent judges, and whether critics are ever acquitted.",
    .meaning "What may be made a crime? The list here is a judgment, and nothing in the model gives it.",
    .model "How long someone is jailed, and whether the punishment fits, can't be said yet."]
  adds := [`Cases.jailedForSpeaking, `Cases.criticsAreFramed, `Cases.criticsAreSingledOut,
    `Cases.jailedForFightingBack, `Cases.jailedForNotPaying, `Phrases.OnlyJailsFor,
    `Phrases.WhoTheyAreMakesNoDifference, `Phrases.FairLaw]
  stage := .challenged

end Prisoners

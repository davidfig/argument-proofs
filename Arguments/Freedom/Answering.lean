import Arguments.Areas.Governing.Table
import Arguments.Areas.Power.Ledger
import Arguments.Freedom.Yours
import Arguments.Core.Record

/-! Do the people who can overrule you have to answer to you?

David's line between being owned and being governed. He added the case that tests it: a minority that
is governed like everyone else, and ends up close to slavery anyway. -/

namespace Answering
open Phrases Cases Governing

/-! ## A vote each, and no way to stop it -/

/-- If nobody outside a group joins its objection, and it's half the country or less, it can't stop
anything, however large the country. What matters is whether anyone would join. -/
theorem without_allies_never {n : Nat} (group w : Fin n → Bool) (alone : ∀ q, w q = true → group q = true)
    (few : 2 * count group ≤ n) : decide (n < 2 * count w) = false := by
  have : count w ≤ count group := List.countP_mono_left fun q _ h => alone q h
  exact decide_eq_false (by omega)

/-- The same two people with one ally can stop it. So a minority others need is in a different position
from one nobody will join, though both have the same votes. -/
theorem with_an_ally_they_can : stoppedByMost enslaving theMinority = false ∧
    stoppedByMost enslaving (fun p => decide (2 ≤ p.val)) = true := by decide

/-! ## A veto for minorities

Slave owners were a minority too. -/

/-- When the two groups are the same size, no number of objections stops slavery without also letting the
owners keep it. -/
theorem no_number_when_sizes_match (enough : Nat → Bool)
    (slaves_can_stop_it : enough (count enslaving.costs) = true) : enough (count freeing.costs) = true :=
  slaves_can_stop_it

/-- But with one owner and three slaves, needing two objections does. So a number can work in one place.
It can't be what makes slavery wrong, or slavery would be fine where there were as many owners as slaves. -/
theorem a_number_can_work_somewhere : ∃ enough : Nat → Bool, enough 3 = true ∧ enough 1 = false :=
  ⟨fun k => decide (2 ≤ k), by decide⟩

/-! ## Asking whose own affairs are at stake -/

/-- A court for people who'd lose their own affairs hears the slaves and not the owners. -/
theorem the_court_tells_them_apart :
    courtNobodyCanOverride enslaving theMinority = true ∧ courtNobodyCanOverride freeing theOwners = false := by decide

/-- The same freeing, if other people can be your own affair. -/
def freeingCalledTaking : Act 5 := { freeing with takesOwn := theOwners }

/-- Then the same court protects the owners. A court is only as good as the line it goes by. -/
theorem call_slaves_property_and_the_court_protects_slavery :
    courtNobodyCanOverride freeingCalledTaking theOwners = true := by decide

/-- That line can't be drawn if people are treated alike: "one person decides for both" doesn't survive
swapping the two. -/
theorem owning_people_isnt_a_line_for_equals : ¬ Ideas.Yours.TreatsAlike Ideas.Yours.masterDecides :=
  Ideas.Yours.no_masters

/-! ## Is "my objection is enough" a new idea? -/

/-- What's being done, seen as one person's situation. They want to keep control of their affairs or they
don't mind. If they mind, they keep it only if the objections stop it. It's their own business only if
it's their own affairs being taken. -/
def asSituation {n : Nat} (r : Ruled n) (p : Fin n) : Situation n Unit where
  rule w i := w p i && r.stops r.act fun q => w q i
  actual _ _ := true
  me := p
  line _ := if r.act.takesOwn p then .mine else .shared

/-- "Whoever loses their own affairs could stop it" says exactly that nobody could interfere with anyone
in their own affairs. So it was already in the library. -/
theorem enough_is_nobody_could_interfere {n : Nat} (r : Ruled n) :
    WhoeverLosesTheirOwnCouldStopIt r ↔ ∀ p, NobodyCouldInterfere (asSituation r p) := by
  constructor
  · intro h p w i mine
    have own : r.act.takesOwn p = true := by
      cases c : r.act.takesOwn p
      · simp [asSituation, c] at mine
      · rfl
    show (w p i && _) = w p i
    cases c : w p i
    · rfl
    · rw [h p own (fun q => w q i) c]; rfl
  · intro h p own w objects
    have := h p (fun q _ => w q) () (by simp [asSituation, own])
    simpa [asSituation, objects] using this

/-! ## And it's too much

Jail takes over someone's life against their will, and a robber jailed by a fair legal system isn't a
slave. What makes a legal system fair is taken up in `Prisoners.lean`. -/

theorem jail_passes_the_repaired_line : NobodysOwnCanBeTakenExceptByFairLaw jailedByAFairLaw :=
  .inl ⟨_, rfl, fun d c h => by cases c <;> cases d <;> first | rfl | exact absurd h (by decide), fun _ => rfl⟩

/-- The repair doesn't let slavery, or the banned religion, back in. -/
theorem slavery_and_the_ban_still_fail : ¬ NobodysOwnCanBeTakenExceptByFairLaw couldBeVotedIntoSlavery ∧
    ¬ NobodysOwnCanBeTakenExceptByFairLaw theirFaithCouldBeBanned :=
  ⟨fun h => h.elim (no_law rfl) fun h => absurd (h 4 (by decide) theMinority (by decide)) (by decide),
   fun h => h.elim (no_law rfl) fun h => absurd (h 4 (by decide) theMinority (by decide)) (by decide)⟩

/-- And it says nothing about shared matters: if nobody's own affairs are taken, it holds of any
rulers at all. So a minority that always loses there needs a different phrase. -/
theorem silent_about_shared_matters (stops : Stops 5) (p : Fin 5) :
    WhoeverLosesTheirOwnCouldStopIt ⟨everythingElsewhere, stops, p⟩ :=
  fun _ taken => absurd (show false = true from taken) (by decide)

@[argument] def record : Argument where
  title := "Do the people who can overrule you answer to you?"
  area := `Areas.governing
  partOf := some `Ideas.Free.record
  question := "Is that the line between being owned and being governed, and does it protect a minority?"
  says := "Only if it means that nobody can take over your own life, except by a fair legal system. And even then, people can be shut out of what they're supposed to share."
  steps := [
    { verdict := .splits, by_ := ``Governing.each_vote_can_decide,
      says := "\"They answer to you\" is several things. Two people with votes that can count could still be voted into slavery." },
    { verdict := .follows, by_ := ``without_allies_never,
      says := "A group that's half the country or less can't stop anything unless somebody joins them." },
    { verdict := .fails, by_ := ``Governing.same_law_isnt_enough,
      says := "\"It's the same law for everyone\" doesn't help. A ban on one group's religion binds everyone and costs only them." },
    { verdict := .fails, by_ := ``Governing.a_veto_protects_owners,
      says := "Nor does a veto for every group that loses by something. Slave owners lose when slaves are freed." },
    { verdict := .follows, by_ := ``the_court_tells_them_apart,
      says := "What tells slaves from owners is whose own life is at stake." },
    { verdict := .fails, by_ := ``call_slaves_property_and_the_court_protects_slavery,
      says := "That's only as good as the line. Count slaves as the owner's own affair, and the same court protects slavery." },
    { verdict := .follows, by_ := ``owning_people_isnt_a_line_for_equals,
      says := "No line that treats people alike lets one person be another's own affair." },
    { verdict := .follows, by_ := ``enough_is_nobody_could_interfere,
      says := "\"My objection is enough when it's my own life\" is an idea the library already had: nobody could interfere." },
    { verdict := .breaks, by_ := ``Governing.jail_isnt_slavery,
      says := "But it's too much. A robber in jail can't stop it either, and isn't a slave." },
    { verdict := .follows, by_ := ``jail_passes_the_repaired_line,
      says := "So the line has to allow for a fair legal system." },
    { verdict := .fails, by_ := ``Governing.judge,
      says := "Somebody has to decide all this. If the judge belongs to the majority, a minority is safe only while the judge is kind." },
    { verdict := .follows, by_ := ``silent_about_shared_matters,
      says := "And it says nothing about what's shared. A minority can be safe in its own affairs and lose every shared vote." },
    { verdict := .fails, by_ := ``Governing.safe_and_still_shut_out,
      says := "So safe rights aren't enough either. Being shut out of everything the society provides is a wrong of its own, closer to apartheid than to slavery." },
    { verdict := .undecided, by_ := ``Governing.worst_tenth_open,
      says := "Losing now and then is politics. Where that turns into being shut out is open." }]
  opponent := "Someone has to keep the court. If the majority stops obeying it, the minority is where it started, so this only moves the question to who keeps the rule."
  endings := [
    .value "How much may be taken as punishment? The US amendment that ended slavery still allowed forced labour for a crime.",
    .value "Is being a danger to others, through no fault of yours, reason enough?",
    .value "How much of what's shared can a group be kept from before it counts as shut out?",
    .fact "What makes a majority obey a court that rules against it?",
    .meaning "Who counts as a person when the line is drawn? Treating people alike only helps those who are counted.",
    .model "Being stopped beforehand and being punished or voted out afterwards aren't told apart."]
  adds := [`Cases.ownedOutright, `Cases.underAnOverseer, `Cases.couldBeVotedIntoSlavery, `Cases.theirFaithCouldBeBanned,
    `Cases.theirJudgeDecides, `Cases.aCourtThatNeverFails, `Cases.slaveOwnerOutvoted, `Cases.jailedByAFairLaw,
    `Cases.keptHomeWhenIll, `Cases.shutOutOfEverythingShared, `Cases.losesNowAndThen, `Cases.leftTheWorstTenth,
    `Phrases.SomebodyCouldStopThem, `Phrases.TheirObjectionCanDecide, `Phrases.ThoseItCostsCouldStopIt,
    `Phrases.TheSameRuleBindsEveryone, `Phrases.WhoeverLosesTheirOwnCouldStopIt,
    `Phrases.NobodysOwnCanBeTakenExceptByFairLaw, `Phrases.ShutOutOfWhatIsShared]
  stage := .challenged

end Answering

import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Claims
import Arguments.Watching.NothingToHide
import Arguments.Areas.Voting.Phrases
import Arguments.Areas.Evidence.Phrases
import Arguments.Areas.Standing.Ledger

/-! A school plan, drawn at random: "it adds rigor and takes nothing away, so it's a good start."

Source: Meagan O'Rourke, "Mamdani's Education Plan for NYC Is Out, and It's Actually Not Terrible",
Reason, 18 December 2026
(https://reason.com/2026/12/18/mamdanis-education-plan-for-nyc-is-out-and-its-actually-not-terrible/).
It was picked by a random number from 128 recent articles, to test the library on an argument nobody
chose for it. The steps, paraphrased:

1. New York spends more than other cities and gets mediocre results, so money alone isn't the answer.
2. Families want more rigor, and the plan adds it: harder programs everywhere, with no entry test,
   and early algebra for sixth graders who are ready.
3. It widens access instead of taking good programs away, which a parents' group it quotes (PLACE
   NYC) calls the most equitable approach.
4. So it's a welcome start, though not a full fix.

It also quotes a critic, Nikole Hannah-Jones: the plan leaves the schools separate. -/

namespace Schools
open Phrases Cases Ideas.Free Ideas.Wanting Power

/-! ## Step 1: "money alone isn't the answer"

Two ideas share this sentence: `IsntEnough` and `DoesntHelp`, in `Areas/Evidence/Phrases.lean`. -/

/-- **"High spending isn't enough"** follows from one city that spends a lot and falls short. -/
theorem high_spending_isnt_enough (start effect spent target : Int)
    (falls_short : outcome start effect spent < target) : IsntEnough start effect spent target :=
  falls_short

/-- **"More spending doesn't help"** doesn't follow. The biggest spender can come last while every
dollar helps, if it started further back. -/
theorem biggest_spender_can_trail_while_money_helps :
    ∃ startA startB effect spentA spentB : Int, ¬ DoesntHelp effect ∧ spentB < spentA ∧
      outcome startA effect spentA < outcome startB effect spentB :=
  ⟨0, 50, 1, 40, 20, by unfold DoesntHelp; decide, by decide⟩

/-- What would make it follow: the cities start level. That's the missing premise. -/
theorem it_follows_from_a_level_start (start effect spentA spentB : Int) (more : spentB < spentA)
    (trails : outcome start effect spentA < outcome start effect spentB) : DoesntHelp effect := by
  suffices effect < 0 by unfold DoesntHelp; omega
  unfold outcome at trails
  have h : effect * (spentA - spentB) < 0 := by rw [Int.mul_sub]; omega
  exact Int.lt_of_not_ge fun pos => absurd (Int.mul_nonneg pos (by omega : 0 ≤ spentA - spentB)) (by omega)

/-! Which one does the article claim? Its words are that more money doesn't improve results, and its
evidence is a comparison with cities that spend less. That's the second claim, and it needs the level
start. Read kindly, as "money alone won't do it", it's the first, which says little. An earlier version
of this file picked the kind reading without saying so. -/

/-! ## Step 2: "rigor" -/

/-- A program: whether the material is harder, and whether you have to qualify to get in. -/
structure Program where
  harder : Bool
  mustQualify : Bool

def specialtyPrograms : Program := ⟨true, false⟩
def earlyAlgebra : Program := ⟨true, true⟩

/-- Every part of the plan is rigorous in the sense of harder material, and only one part is in the
sense of having to qualify. So the plan answers families who want harder work. Whether it answers an
attack on "merit" depends on what merit is: an open course marked to a demanding standard rewards it
without anyone having to qualify. -/
theorem two_kinds_of_rigor :
    (specialtyPrograms.harder ∧ earlyAlgebra.harder) ∧
    (earlyAlgebra.mustQualify ∧ ¬ specialtyPrograms.mustQualify) := by decide

/-! ## Step 3: "add, don't take away" -/

/-- If nobody loses, most aren't hurt. "Nobody loses" is assumed, and the plan itself puts it in doubt:
it also replaces reading and maths teaching across the city, so a school doing well under the old
way has something taken away. -/
theorem adding_hurts_nobody (m : Measure) (someone : m ≠ []) (none_lose : ∀ e ∈ m, 0 ≤ e) :
    MostArentHurt m = true := by
  have all : m.filter (fun e => decide (0 ≤ e)) = m :=
    List.filter_eq_self.mpr fun e h => decide_eq_true (none_lose e h)
  have := List.length_pos_iff.mpr someone
  unfold MostArentHurt; rw [all]; exact decide_eq_true (by omega)

/-- Most may still gain nothing. -/
theorem most_may_gain_nothing : MostArentHurt [5, 0, 0] = true ∧ MostGain [5, 0, 0] = false := by
  decide

/-- If a change leaves you no worse off in your own affairs, you have nothing left to object to in
where you end up. This is stronger than "you can't object to the *change*", which the model can't say
yet. The article doesn't claim either. -/
@[contested] def NoWorseOffNoComplaint (c : Power.World) : Prop :=
  ∀ {n : Nat} {I : Type} (before after : Situation n I) (m : Mind) (price : Nat),
    (∀ i, before.line i = .mine → before.rule before.actual i = before.actual before.me i →
      after.rule after.actual i = after.actual after.me i) → ¬ c.complaintAboutPower ⟨after, m⟩ price

/-- A slave passed from a cruel owner to a kind one is better off, and still has a complaint. -/
@[clash] theorem a_kinder_owner_is_an_improvement (c : Power.World) (improved : NoWorseOffNoComplaint c)
    (slave : KindOwnersSlave c) : False :=
  improved cruelMaster kindMaster raised _ (fun _ _ _ => rfl) (slave (c.bearable + 1) (Nat.lt_succ_self _))

/-! ## The critic: separate all the same -/

/-- Which school each of two groups goes to, and how good each school is. -/
structure City where
  school : Bool → Bool
  quality : Bool → Int

def Separate (c : City) : Prop := c.school true ≠ c.school false

/-- Better schools and separate schools can go together: every child's school can improve while the
schools stay exactly as separate. That's all this shows. What's in dispute is whether a plan like that
deserves a welcome, and her complaint is that it does too *little*, which this all-or-nothing `City`
can't say. -/
theorem both_can_be_right : ∃ before after : City,
    (∀ g, before.quality (before.school g) < after.quality (after.school g)) ∧
    Separate before ∧ Separate after :=
  ⟨⟨id, fun _ => 0⟩, ⟨id, fun _ => 1⟩, fun g => by cases g <;> decide, by unfold Separate; decide,
    by unfold Separate; decide⟩

/-- And improving both schools can't answer her if children are sorted by who they are. What she has
to show is that they are, and not only by where they live: that case is open. -/
theorem improving_isnt_an_answer (s : Standing.World) (sorted : Standing.SortedByWhoYouAre s)
    (d : Decision) (who : d.ground = .whoTheyAre) (more : Nat) (g : Bool) :
    s.complaintAboutStanding { d with gets := fun g => d.gets g + more } g :=
  sorted { d with gets := fun g => d.gets g + more } who g

/-! ## What the critic did to the library

When this file was first run, the shared world had one word, `complaint`, and two older commitments
already answered her. Nobody interferes with the children's own affairs, so by `NoPowerNoComplaint`
they had none. And if a majority had voted for separate schools, then by `LosingASharedVote` they had
none either. The build passed: nothing clashed, because the answers were wrong *together*.

Both claims are right about power, and she isn't talking about power. So the word became a phrase,
`complaintAboutPower`, and the two results below now say only what they should. -/

/-- A resident with full rights and no vote has no complaint about power over their own affairs.
Whether they have one about not being counted as an equal is open, as `Say.lean` left it. -/
theorem the_outsiders_complaint_isnt_about_power (c : Power.World) (noPower : Watching.NoPowerNoComplaint c)
    (price : Nat) : ¬ c.complaintAboutPower ⟨protectedOutsider, raised⟩ price :=
  noPower _ _ split_on_the_outsider.1 raised_is_unsteered

/-- Read the shared matter as which school your children may go to. Being outvoted on it isn't a
complaint about power either. -/
theorem nor_is_a_vote_for_separate_schools (c : Power.World) (road : LosingASharedVote c) (price : Nat) :
    ¬ c.complaintAboutPower ⟨lostTheVote, raised⟩ price := road price

/-! ## The record -/

@[argument] def record : Argument where
  title := "A school plan that adds and takes nothing away"
  area := `Areas.evidence
  source := some {
    author := "Meagan O'Rourke"
    title := "Mamdani's Education Plan for NYC Is Out, and It's Actually Not Terrible"
    date := "18 December 2026"
    url := "https://reason.com/2026/12/18/mamdanis-education-plan-for-nyc-is-out-and-its-actually-not-terrible/" }
  question := "Is a plan that adds rigor and closes nothing a good start?"
  says := "New York spends a lot and gets mediocre results, families want rigor, and this plan adds it without taking good programs away. So it's a welcome start."
  steps := [
    { verdict := .follows, by_ := ``high_spending_isnt_enough,
      says := "\"Money alone won't do it\" follows, and says little." },
    { verdict := .fails, by_ := ``biggest_spender_can_trail_while_money_helps,
      says := "\"More spending doesn't help\" is closer to the article's words, and doesn't: the biggest spender may have started further back." },
    { verdict := .breaks, by_ := ``falling_short_somewhere_is_empty,
      says := "The library's first \"isn't enough\" was true of any spending at all, so it said nothing." },
    { verdict := .splits, by_ := ``two_kinds_of_rigor,
      says := "\"Rigor\" is two things: harder work, and having to qualify." },
    { verdict := .follows, by_ := ``adding_hurts_nobody,
      says := "If nobody loses, most people aren't hurt. But the plan also replaces how reading and maths are taught, so somebody may." },
    { verdict := .fails, by_ := ``a_kinder_owner_is_an_improvement,
      says := "Being no worse off doesn't mean there's nothing left to object to in where you end up." },
    { verdict := .follows, by_ := ``both_can_be_right,
      says := "Every school can improve while they stay as separate, so the article's hope and its critic's complaint can both be true." },
    { verdict := .breaks, by_ := ``nor_is_a_vote_for_separate_schools,
      says := "The critic's complaint isn't about power, though the library's old word \"complaint\" had already dismissed it." }]
  opponent := "The schools stay separate all the same, and improving both doesn't answer that if children are sorted by who they are."
  endings := [
    .value "Does a plan that helps everyone a little and leaves the schools separate deserve a welcome? That's the article's conclusion, and it's a judgment.",
    .model "Separation comes in degrees, and a complaint can be about a change and not where it leaves you. Neither can be said yet.",
    .fact "Did the cities being compared start level?",
    .fact "Are children sorted by who they are, or only by where they live?",
    .value "Is a school across town being better a complaint in itself?"]
  adds := [`Phrases.IsntEnough, `Phrases.DoesntHelp, `Phrases.GetJustAsGood, `Phrases.SortedByWho, `Phrases.EveryoneHeard, `Cases.separateSchools, `Cases.busRoute, `Cases.residentWithNoVote, `Cases.betterSchoolsAcrossTown, `Standing.SortedByWhoYouAre, `Standing.SeparateSchools, `Standing.DifferentNeeds, `Standing.SeparateButEqual, `Standing.EqualMeansTheSame, `Standing.NoSay, `Standing.BetterAcrossTown]
  stage := .challenged

end Schools

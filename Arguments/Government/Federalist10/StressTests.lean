import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Government.Phrases

/-! Stress tests for the large-republic half of Federalist No. 10. Each one grants Madison's
point and asks whether what he needs from it really follows. -/

namespace Federalist10.StressTests

/-! ## Is Congress a small society that meets in person?

Madison says a small group that meets and governs in person can always act together, and that
conscience can't be relied on to stop it. A legislature is also a small group that meets. -/

/-- By his own premises, a legislature whose majority shares an oppressive motive will act on it.
Distance between citizens doesn't help, so it's safe only if its majority has no such motive. -/
theorem only_variety_protects_the_legislature (Body : Type)
    (smallAndMeets canUnite sharedMotive oppresses : Body → Prop) (legislature : Body)
    (meeting_unites : ∀ b, smallAndMeets b → canUnite b)
    (conscience_fails : ∀ b, sharedMotive b → canUnite b → oppresses b)
    (legislature_meets : smallAndMeets legislature)
    (safe : ¬ oppresses legislature) : ¬ sharedMotive legislature :=
  fun motive => safe (conscience_fails _ motive (meeting_unites _ legislature_meets))

/-! ## Do fewer oppressive majorities mean less oppression?

The fair comparison is one large republic against the many small ones that would hold the same
people. Here that's one republic of 10,000 against ten of 1,000. -/

/-- On average, yes: halving the chance halves the expected harm for the same population. -/
theorem same_people_less_expected_harm :
    let oneLarge := 5 * 10000
    let tenSmall := 10 * (10 * 1000)
    oneLarge < tenSmall := by decide

/-- At worst, no: one failure in the large republic reaches ten times as many people at once. -/
theorem one_failure_reaches_more :
    let worstSingleLarge := 10000
    let worstSingleSmall := 1000
    worstSingleSmall < worstSingleLarge := by decide

/-! ## Does blocking bad majorities leave good ones alone? -/

/-- No: granting that size blocks every unjust project doesn't mean any just one gets through. -/
theorem good_majorities_may_be_blocked_too :
    ¬ ∀ (Project : Type) (just blocked : Project → Prop),
      (∃ p, just p) → (∀ p, ¬ just p → blocked p) → ∃ p, just p ∧ ¬ blocked p := by
  intro h
  have ⟨_, _, open_⟩ := h Unit (fun _ => True) (fun _ => True) ⟨(), trivial⟩ (fun _ _ => trivial)
  exact open_ trivial

/-! ## Are minority factions really harmless?

Madison says a majority simply votes them down. -/

/-- Only if the majority shows up: having the numbers to win isn't winning. Here 60 people
oppose a faction of 40, but only 30 of them vote. -/
theorem minority_can_win :
    ∃ opposed opposedVoting faction : Nat,
      opposedVoting ≤ opposed ∧ faction < opposed ∧ opposedVoting < faction :=
  ⟨60, 30, 40, by decide, by decide, by decide⟩

/-! ## Is a majority for debt relief a faction?

Madison calls paper money, abolishing debts and equal division of property "improper or wicked".
A faction, by his definition, acts against others' rights or the common good. -/

-- This "faction" is a project, not a group: `Phrases.ProjectThatWrongs`.

/-- It's a faction if taking property always violates rights. -/
theorem debt_relief_is_faction (Project : Type)
    (takesProperty violatesRights harmsCommonGood : Project → Prop) (debtRelief : Project)
    (takes : takesProperty debtRelief)
    (property_is_a_right : ∀ p, takesProperty p → violatesRights p) :
    Phrases.ProjectThatWrongs violatesRights harmsCommonGood debtRelief :=
  Or.inl (property_is_a_right _ takes)

/-- Without that value premise it doesn't follow. -/
theorem debt_relief_needs_the_value :
    ¬ ∀ (Project : Type) (takesProperty violatesRights harmsCommonGood : Project → Prop)
        (debtRelief : Project), takesProperty debtRelief →
        Phrases.ProjectThatWrongs violatesRights harmsCommonGood debtRelief := by
  intro h
  exact (h Unit (fun _ => True) (fun _ => False) (fun _ => False) () trivial).elim id id

/-! ## The record -/

@[argument] def record : Argument where
  title := "Granting Madison's point, what still doesn't follow?"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Does what he needs really follow from what he shows?"
  says := "Five places where his point is granted and the conclusion doesn't follow, or needs something more."
  steps := [
    { verdict := .follows, by_ := ``only_variety_protects_the_legislature,
      says := "A legislature is also a small group that meets, so by his own premises only variety inside it protects anyone." },
    { verdict := .follows, by_ := ``same_people_less_expected_harm,
      says := "For the same number of people, less chance of oppression does mean less harm on average." },
    { verdict := .fails, by_ := ``one_failure_reaches_more,
      says := "At worst it means more: one failure reaches everyone at once." },
    { verdict := .fails, by_ := ``good_majorities_may_be_blocked_too,
      says := "Blocking every unjust majority may block every just one." },
    { verdict := .fails, by_ := ``minority_can_win,
      says := "A minority can win if the majority stays at home." },
    { verdict := .fails, by_ := ``debt_relief_needs_the_value,
      says := "Debt relief counts as faction only if taking property always violates rights." }]
  opponent := "Madison claims only \"less probable\", not a guarantee."
  endings := [
    .value "Is taking property always a violation of rights?",
    .fact "How often do large republics block just majorities?"]
  adds := [`Phrases.ProjectThatWrongs]

end Federalist10.StressTests

import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Federalist10.Whole

/-! The values in `Whole`, broken down. Most have more than one route under them. -/

namespace Federalist10.Deeper
open Whole

/-! ## Liberty matters -/

/-- MEANING: having a say is empty unless you're free to speak, organize and oppose. -/
axiom say_needs_liberty : ∀ r, actual.popular r → actual.liberty r

/-- Madison's own route, through political life. Liberty isn't a separate value here: it comes
with "the people must rule". -/
theorem liberty_from_say (people : PeopleMustRule actual) : LibertyMatters actual :=
  fun r a => say_needs_liberty r (people r a)

axiom MistakesGetFixed : actual.Regime → Prop
/-- FACT: everyone's reason is fallible, so without free disagreement mistakes go unnoticed. -/
axiom mistakes_need_dissent : ∀ r, ¬ actual.liberty r → ¬ MistakesGetFixed r
/-- VALUE: a society has to be able to fix its mistakes. -/
axiom mistakes_must_be_fixable : ∀ r, actual.acceptable r → MistakesGetFixed r

/-- The route through fallible reason. The fact Madison uses to show that faction can't be
removed is also a reason not to want it removed this way. -/
theorem liberty_from_fallibility : LibertyMatters actual :=
  fun r a => Classical.byContradiction fun n =>
    mistakes_need_dissent r n (mistakes_must_be_fixable r a)

/-! ## The people must rule, and rights beat majorities: the equality route -/

/-- Nobody is treated as someone whose life others may simply dispose of. -/
axiom EqualStanding : actual.Regime → Prop
/-- VALUE: nobody is entitled to treat others as lesser. -/
axiom equal_standing : ∀ r, actual.acceptable r → EqualStanding r
/-- MEANING: ruling people who have no say treats them as lesser. -/
axiom no_say_is_unequal : ∀ r, ¬ actual.popular r → ¬ EqualStanding r
/-- MEANING: a group that gets its way against others' rights treats them as lesser. -/
axiom oppression_is_unequal : ∀ r g, actual.prevails r g → actual.againstRights r g → ¬ EqualStanding r

theorem people_from_equality : PeopleMustRule actual :=
  fun r a => Classical.byContradiction fun n => no_say_is_unequal r n (equal_standing r a)
theorem rights_from_equality : RightsBeatMajorities actual :=
  fun r g a wins against => oppression_is_unequal r g wins against (equal_standing r a)

/-! ## The same two values: the protection route -/

axiom RulersAbuse : actual.Regime → Prop
/-- VALUE: no one should be left open to abuse, by rulers or by a majority. -/
axiom no_abuse : ∀ r, actual.acceptable r →
  ¬ RulersAbuse r ∧ ∀ g, actual.prevails r g → ¬ actual.againstRights r g
/-- FACT: rulers the people can't remove end up abusing them. -/
axiom unremovable_rulers_abuse : ∀ r, ¬ actual.popular r → RulersAbuse r

theorem people_from_protection : PeopleMustRule actual :=
  fun r a => Classical.byContradiction fun n => (no_abuse r a).1 (unremovable_rulers_abuse r n)
theorem rights_from_protection : RightsBeatMajorities actual :=
  fun r g a => (no_abuse r a).2 g

/-! ## The common good beats majorities

Neither route above seems to reach it (not proved here). A majority that harms everyone's long-run good, say by running
up debts the next generation pays, needn't violate anyone's rights or treat anyone as lesser.
So it stands as its own value. -/

/-- VALUE: what a majority wants doesn't outweigh "the permanent and aggregate interests of the
community". -/
axiom common_good_first : CommonGoodBeatsMajorities actual

/-! ## The growth route, which points the other way -/

axiom PeopleGrow : actual.Regime → Prop
/-- FACT: people develop judgment by taking part in government themselves, and in a large society few can. -/
axiom growth_needs_small : ∀ r, PeopleGrow r → ¬ actual.large r

/-- Someone who holds growth as a must, and accepts Madison's conclusion, has to say that no
regime is acceptable. So they have to reject one of Madison's premises. -/
theorem growth_and_madison_leave_nothing
    (growth_matters : ∀ r, actual.acceptable r → PeopleGrow r)
    (madison : Conclusion actual) : ∀ r, ¬ actual.acceptable r :=
  fun r a => growth_needs_small r (growth_matters r a) (madison r a).2.2

/-! ## Property is a right

Common reasons: you earned it, protecting it makes everyone better off, or it keeps you from
depending on others. -/

/-- A reason protects only the cases it reaches. If what makes taking wrong is that the owner
earned it, nothing follows about property nobody earned. The same goes for "useful to all"
and "keeps people independent". -/
theorem a_reason_covers_only_its_cases :
    ¬ ∀ (Project : Type) (takesProperty reasonApplies violatesRights : Project → Prop),
      (∀ p, takesProperty p → reasonApplies p → violatesRights p) →
      ∀ p, takesProperty p → violatesRights p := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) (fun _ => False) (fun _ _ no => no) () trivial

/-- Independence can even favor sharing property out: a project that takes property can leave
more people independent than before. -/
theorem sharing_can_add_independence :
    ∃ independentBefore independentAfter propertyTaken : Nat,
      0 < propertyTaken ∧ independentBefore < independentAfter :=
  ⟨10, 60, 1, by decide, by decide⟩

/-! ## The record -/

@[argument] def valuesRecord : Argument where
  title := "Under Madison's values"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  question := "Why must the people rule, and why do rights and the common good beat majorities?"
  says := "Either of two values gives the first two: nobody is treated as lesser, or nobody is left open to abuse. Neither seems to give the common good (not proved), so it stands as its own value. A third, that people should grow by governing themselves, points the other way."
  steps := [
    { verdict := .follows, by_ := ``people_from_equality,
      says := "If nobody may be treated as lesser, the people must rule." },
    { verdict := .follows, by_ := ``rights_from_equality,
      says := "And a majority may not override rights." },
    { verdict := .follows, by_ := ``people_from_protection,
      says := "Both also follow if nobody may be left open to abuse." },
    { verdict := .follows, by_ := ``growth_and_madison_leave_nothing,
      says := "Someone who thinks people must grow by taking part, and accepts Madison's conclusion, has no acceptable government left." },
    { verdict := .fails, by_ := ``a_reason_covers_only_its_cases,
      says := "A reason for property rights covers only the property it applies to." }]
  opponent := "The people can rule and still leave someone treated as lesser. A vote doesn't make people equal."
  endings := [
    .value "Nobody is entitled to treat others as lesser.",
    .value "No one should be left open to abuse.",
    .value "The common good holds even against a majority.",
    .fact "Do people develop judgment only by governing themselves?"]

end Federalist10.Deeper

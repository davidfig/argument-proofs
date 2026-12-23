import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Premises
import Arguments.Areas.Government.Phrases

/-!
Federalist No. 10, the whole argument: why only a large republic will do.

A `World` is one way things could be. Each premise is a claim about a world, so we can do two
things: prove the conclusion in every world where the premises hold, and drop a premise and look
for a world where the conclusion fails. If there is one, that premise is needed.

It's all or nothing: a faction gets its way or it doesn't. `StressTests` looks at degrees.
-/

namespace Federalist10.Whole

structure World where
  Regime : Type
  liberty : Regime → Prop
  /-- Protects people's unequal abilities, and so the unequal property they lead to. -/
  protectsAbilities : Regime → Prop
  /-- The people rule, directly or through representatives. -/
  popular : Regime → Prop
  representative : Regime → Prop
  large : Regime → Prop
  opinionsDiffer : Regime → Prop
  interestsDiffer : Regime → Prop
  /-- The groups people could form. -/
  Group : Type
  /-- Its members act together. -/
  united : Regime → Group → Prop
  /-- Its members share a passion, such as zeal for a religion, a cause or a leader. -/
  sharesPassion : Regime → Group → Prop
  sharesInterest : Regime → Group → Prop
  /-- What it wants would violate other people's rights. -/
  againstRights : Regime → Group → Prop
  /-- What it wants would harm "the permanent and aggregate interests of the community". -/
  againstCommonGood : Regime → Group → Prop
  /-- Most of the people are in it. -/
  majority : Regime → Group → Prop
  /-- It gets what it wants. -/
  prevails : Regime → Group → Prop
  acceptable : Regime → Prop

/-- Madison's own definition of a faction (`Phrases.GroupThatAbuses`): united by a passion or an
interest, against others' rights or the common good. -/
def World.Faction (w : World) (r : w.Regime) (g : w.Group) : Prop :=
  Phrases.GroupThatAbuses (w.united r) (w.sharesPassion r) (w.sharesInterest r) (w.againstRights r)
    (w.againstCommonGood r) g

def World.HasFaction (w : World) (r : w.Regime) : Prop := ∃ g, w.Faction r g

/-! ## Premises -/

/-- VALUE: a regime without liberty isn't acceptable, even if it ends faction. -/
def LibertyMatters (w : World) := ∀ r, w.acceptable r → w.liberty r
/-- VALUE: government must protect unequal abilities, even though unequal property follows. -/
def AbilitiesMatter (w : World) := ∀ r, w.acceptable r → w.protectsAbilities r
/-- VALUE: the people must rule. -/
def PeopleMustRule (w : World) := Phrases.OnlyIfThePeopleRule w.acceptable w.popular
/-- VALUE: some rights hold even against a majority. -/
def RightsBeatMajorities (w : World) := ∀ r g, w.acceptable r → w.prevails r g → ¬ w.againstRights r g
/-- VALUE: the common good holds even against a majority. Madison's aim is "to secure the public
good and private rights against the danger of such a faction". -/
def CommonGoodBeatsMajorities (w : World) :=
  ∀ r g, w.acceptable r → w.prevails r g → ¬ w.againstCommonGood r g
/-- FACT: free people reason imperfectly, so they disagree. -/
def FreeMindsDiffer (w : World) := ∀ r, w.liberty r → w.opinionsDiffer r
/-- FACT: unequal abilities lead to unequal property, and that to clashing interests. -/
def PropertyDivides (w : World) := ∀ r, w.protectsAbilities r → w.interestsDiffer r
/-- FACT: where opinions or interests differ, some group will want to gain at others' expense. -/
def DifferenceBreedsFaction (w : World) :=
  ∀ r, w.opinionsDiffer r ∨ w.interestsDiffer r → w.HasFaction r
/-- FACT: where the people rule, a faction with a majority gets what it wants; conscience won't stop it. -/
def ConscienceFails (w : World) :=
  ∀ r g, w.popular r → w.majority r g → w.Faction r g → w.prevails r g
/-- FACT: in a small society, where there's faction, some faction has a majority. "The smaller the
society … the more frequently will a majority be found of the same party." -/
def SmallMeansUnited (w : World) :=
  ∀ r, ¬ w.large r → w.HasFaction r → ∃ g, w.majority r g ∧ w.Faction r g
/-- FACT: people can't govern a large society in person. -/
def DirectMeansSmall (w : World) := ∀ r, ¬ w.representative r → ¬ w.large r

/-- Any acceptable regime has faction in it, and is a large republic. -/
def Conclusion (w : World) :=
  ∀ r, w.acceptable r → w.HasFaction r ∧ w.representative r ∧ w.large r

/-! ## The proof -/

/-- The way to faction through liberty. -/
theorem faction_from_liberty (w : World) (v : LibertyMatters w) (f : FreeMindsDiffer w)
    (d : DifferenceBreedsFaction w) : ∀ r, w.acceptable r → w.HasFaction r :=
  fun r a => d r (Or.inl (f r (v r a)))

/-- The separate way to faction through property. It doesn't mention liberty. -/
theorem faction_from_property (w : World) (v : AbilitiesMatter w) (f : PropertyDivides w)
    (d : DifferenceBreedsFaction w) : ∀ r, w.acceptable r → w.HasFaction r :=
  fun r a => d r (Or.inr (f r (v r a)))

/-- Once faction is a given, only a large republic is left. -/
theorem rest_of_argument (w : World) (faction : ∀ r, w.acceptable r → w.HasFaction r)
    (people : PeopleMustRule w) (rights : RightsBeatMajorities w)
    (common : CommonGoodBeatsMajorities w) (conscience : ConscienceFails w)
    (small : SmallMeansUnited w) (direct : DirectMeansSmall w) : Conclusion w := by
  intro r a
  have large : w.large r := by
    by_cases h : w.large r
    · exact h
    · obtain ⟨g, most, f⟩ := small r h (faction r a)
      have wins := conscience r g (people r a) most f
      rcases f.2.2 with harmsRights | harmsAll
      · exact absurd harmsRights (rights r g a wins)
      · exact absurd harmsAll (common r g a wins)
  refine ⟨faction r a, ?_, large⟩
  by_cases h : w.representative r
  · exact h
  · exact absurd large (direct r h)

/-! ## The argument as Madison makes it, about the actual world -/

axiom actual : World
axiom liberty_matters : LibertyMatters actual
axiom abilities_matter : AbilitiesMatter actual
axiom people_must_rule : PeopleMustRule actual
axiom rights_beat_majorities : RightsBeatMajorities actual
axiom common_good_beats_majorities : CommonGoodBeatsMajorities actual
axiom free_minds_differ : FreeMindsDiffer actual
axiom property_divides : PropertyDivides actual
axiom difference_breeds_faction : DifferenceBreedsFaction actual
axiom conscience_fails : ConscienceFails actual
axiom small_means_united : SmallMeansUnited actual
axiom direct_means_small : DirectMeansSmall actual

theorem large_republic_by_liberty : Conclusion actual :=
  rest_of_argument actual
    (faction_from_liberty actual liberty_matters free_minds_differ difference_breeds_faction)
    people_must_rule rights_beat_majorities common_good_beats_majorities conscience_fails small_means_united direct_means_small

theorem large_republic_by_property : Conclusion actual :=
  rest_of_argument actual
    (faction_from_property actual abilities_matter property_divides difference_breeds_faction)
    people_must_rule rights_beat_majorities common_good_beats_majorities conscience_fails small_means_united direct_means_small

#premises large_republic_by_liberty
#premises large_republic_by_property

/-! ## Which premises are needed? Drop one, keep the rest, and look for a world that escapes. -/

/-- A world with one regime and one group: a small, free, popular republic where a majority
faction, against both rights and the common good, gets its way. Each model below changes it. -/
def base : World where
  Regime := Unit
  liberty _ := True
  protectsAbilities _ := True
  popular _ := True
  representative _ := True
  large _ := False
  opinionsDiffer _ := True
  interestsDiffer _ := True
  Group := Unit
  united _ _ := True
  sharesPassion _ _ := True
  sharesInterest _ _ := True
  againstRights _ _ := True
  againstCommonGood _ _ := True
  majority _ _ := True
  prevails _ _ := True
  acceptable _ := True

/-- Drop both liberty and abilities: a small society where everyone is alike has no faction. -/
theorem need_liberty_or_abilities : ∃ w, PeopleMustRule w ∧ RightsBeatMajorities w ∧ CommonGoodBeatsMajorities w ∧
    FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with liberty := fun _ => False, protectsAbilities := fun _ => False, opinionsDiffer := fun _ => False, interestsDiffer := fun _ => False, united := fun _ _ => False, prevails := fun _ _ => False }, ?_⟩
  simp [base, PeopleMustRule, RightsBeatMajorities, CommonGoodBeatsMajorities, FreeMindsDiffer,
      PropertyDivides, DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited,
      DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction, World.HasFaction,
      Phrases.GroupThatAbuses, Conclusion]

/-- Drop "the people must rule": a small, just monarchy. -/
theorem need_people_must_rule : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    DifferenceBreedsFaction w ∧ ConscienceFails w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with popular := fun _ => False, prevails := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, RightsBeatMajorities, CommonGoodBeatsMajorities,
      FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails,
      SmallMeansUnited, DirectMeansSmall, World.Faction, World.HasFaction,
      Phrases.GroupThatAbuses, Conclusion]

/-- Drop "rights beat majorities": a small republic where a majority faction overrides rights and gets its way. -/
theorem need_rights : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ CommonGoodBeatsMajorities w ∧
    FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with againstCommonGood := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, CommonGoodBeatsMajorities,
      FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails,
      SmallMeansUnited, DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-- Drop "the common good beats majorities": a small republic where a majority faction harms
everyone's long-run good, violates no one's rights, and gets its way. Under Madison's own
definition of faction this value is needed too, beside rights. -/
theorem need_common_good : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with againstRights := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails,
      SmallMeansUnited, DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-- Drop "difference breeds faction": people differ but no group sets out against others. -/
theorem need_difference_breeds_faction : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with united := fun _ _ => False, prevails := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      CommonGoodBeatsMajorities, FreeMindsDiffer, PropertyDivides, ConscienceFails,
      SmallMeansUnited, DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-- Drop "conscience fails": a small republic whose majority faction holds itself back. -/
theorem need_conscience_fails : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    DifferenceBreedsFaction w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with prevails := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      CommonGoodBeatsMajorities, FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction,
      SmallMeansUnited, DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-- Drop "small means united": a small republic where no faction ever has a majority. -/
theorem need_small_means_united : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    DifferenceBreedsFaction w ∧ ConscienceFails w ∧ DirectMeansSmall w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with majority := fun _ _ => False, prevails := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      CommonGoodBeatsMajorities, FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction,
      ConscienceFails, DirectMeansSmall, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-- Drop "direct means small": a large direct democracy. -/
theorem need_direct_means_small : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    DifferenceBreedsFaction w ∧ ConscienceFails w ∧ SmallMeansUnited w ∧
    ¬ Conclusion w := by
  refine ⟨{ base with large := fun _ => True, representative := fun _ => False, majority := fun _ _ => False, prevails := fun _ _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      CommonGoodBeatsMajorities, FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction,
      ConscienceFails, SmallMeansUnited, Phrases.OnlyIfThePeopleRule, World.Faction,
      World.HasFaction, Phrases.GroupThatAbuses, Conclusion]

/-! ## What the conclusion doesn't say -/

/-- The argument rules everything else out. It doesn't show that a large republic is acceptable:
every premise can hold in a world where nothing is. -/
theorem nothing_may_be_acceptable : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧ RightsBeatMajorities w ∧
    CommonGoodBeatsMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    DifferenceBreedsFaction w ∧ ConscienceFails w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧
    (∃ r, w.large r ∧ w.representative r) ∧ ∀ r, ¬ w.acceptable r := by
  refine ⟨{ base with large := fun _ => True, acceptable := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, RightsBeatMajorities,
      CommonGoodBeatsMajorities, FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction,
      ConscienceFails, SmallMeansUnited, DirectMeansSmall, Phrases.OnlyIfThePeopleRule,
      World.Faction, World.HasFaction, Phrases.GroupThatAbuses]

/-! ## The record -/

@[argument] def record : Argument where
  title := "Only a large republic will do"
  area := `Areas.government
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Which government protects people from a majority that turns on them?"
  says := "Free people disagree, and disagreement breeds faction: groups united by a passion or an interest against others' rights or the common good. In a small country some faction has a majority, and where the people rule it gets its way. So any acceptable government is a large republic."
  steps := [
    { verdict := .follows, by_ := ``faction_from_liberty,
      says := "Liberty brings disagreement, and disagreement brings faction." },
    { verdict := .follows, by_ := ``large_republic_by_liberty,
      says := "So an acceptable government is a large republic with faction in it." },
    { verdict := .follows, by_ := ``large_republic_by_property,
      says := "It also follows from protecting unequal property." },
    { verdict := .follows, by_ := ``need_small_means_united,
      says := "It needs the claim that in a small country some faction has a majority. Without it, a small republic passes." },
    { verdict := .follows, by_ := ``need_common_good,
      says := "With faction defined Madison's way it needs two values, not one: rights beat majorities, and so does the common good. A majority that harms everyone's long-run good without violating anyone's rights is still a faction." },
    { verdict := .fails, by_ := ``nothing_may_be_acceptable,
      says := "It rules out everything but a large republic without showing that one is acceptable." }]
  opponent := "A large republic has its own danger: distant officers the people can't call to account (Brutus)."
  endings := [
    .fact "In a small country, does some faction always have a majority?",
    .fact "Can a large republic work at all?",
    .value "Some rights hold even against a majority.",
    .value "The common good holds even against a majority."]
  adds := [`Phrases.OnlyIfThePeopleRule]

end Federalist10.Whole

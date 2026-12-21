import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Premises
import Arguments.Areas.Government.Phrases

/-!
Federalist No. 10, the whole argument: why only a large republic will do.

A `World` is one way things could be. Each premise is a claim about a world, so we can do two
things: prove the conclusion in every world where the premises hold, and drop a premise and look
for a world where the conclusion fails. If there is one, that premise is needed.

It's all or nothing: a regime is oppressive or it isn't. `StressTests` looks at degrees.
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
  /-- Some group would gain by harming others' rights or the common good, and wants to. -/
  faction : Regime → Prop
  /-- A majority with a shared motive can find each other and act together. -/
  majorityCanUnite : Regime → Prop
  /-- The majority overrides other people's rights. -/
  oppressive : Regime → Prop
  acceptable : Regime → Prop

/-! ## Premises -/

/-- VALUE: a regime without liberty isn't acceptable, even if it ends faction. -/
def LibertyMatters (w : World) := ∀ r, w.acceptable r → w.liberty r
/-- VALUE: government must protect unequal abilities, even though unequal property follows. -/
def AbilitiesMatter (w : World) := ∀ r, w.acceptable r → w.protectsAbilities r
/-- VALUE: the people must rule. -/
def PeopleMustRule (w : World) := Phrases.OnlyIfThePeopleRule w.acceptable w.popular
/-- VALUE: some rights hold even against a majority. -/
def RightsBeatMajorities (w : World) := ∀ r, w.acceptable r → ¬ w.oppressive r
/-- FACT: free people reason imperfectly, so they disagree. -/
def FreeMindsDiffer (w : World) := ∀ r, w.liberty r → w.opinionsDiffer r
/-- FACT: unequal abilities lead to unequal property, and that to clashing interests. -/
def PropertyDivides (w : World) := ∀ r, w.protectsAbilities r → w.interestsDiffer r
/-- FACT: where opinions or interests differ, some group will want to gain at others' expense. -/
def DifferenceBreedsFaction (w : World) :=
  ∀ r, w.opinionsDiffer r ∨ w.interestsDiffer r → w.faction r
/-- FACT: where the people rule, a faction that can unite a majority will oppress; conscience won't stop it. -/
def ConscienceFails (w : World) :=
  ∀ r, w.popular r → w.faction r → w.majorityCanUnite r → w.oppressive r
/-- FACT: in a small society a majority can always unite. -/
def SmallMeansUnited (w : World) := ∀ r, ¬ w.large r → w.majorityCanUnite r
/-- FACT: people can't govern a large society in person. -/
def DirectMeansSmall (w : World) := ∀ r, ¬ w.representative r → ¬ w.large r

/-- Any acceptable regime has faction in it, and is a large republic. -/
def Conclusion (w : World) :=
  ∀ r, w.acceptable r → w.faction r ∧ w.representative r ∧ w.large r

/-! ## The proof -/

/-- The way to faction through liberty. -/
theorem faction_from_liberty (w : World) (v : LibertyMatters w) (f : FreeMindsDiffer w)
    (d : DifferenceBreedsFaction w) : ∀ r, w.acceptable r → w.faction r :=
  fun r a => d r (Or.inl (f r (v r a)))

/-- The separate way to faction through property. It doesn't mention liberty. -/
theorem faction_from_property (w : World) (v : AbilitiesMatter w) (f : PropertyDivides w)
    (d : DifferenceBreedsFaction w) : ∀ r, w.acceptable r → w.faction r :=
  fun r a => d r (Or.inr (f r (v r a)))

/-- Once faction is a given, only a large republic is left. -/
theorem rest_of_argument (w : World) (faction : ∀ r, w.acceptable r → w.faction r)
    (people : PeopleMustRule w) (rights : RightsBeatMajorities w) (conscience : ConscienceFails w)
    (small : SmallMeansUnited w) (direct : DirectMeansSmall w) : Conclusion w := by
  intro r a
  have large : w.large r := by
    by_cases h : w.large r
    · exact h
    · exact absurd (conscience r (people r a) (faction r a) (small r h)) (rights r a)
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
axiom free_minds_differ : FreeMindsDiffer actual
axiom property_divides : PropertyDivides actual
axiom difference_breeds_faction : DifferenceBreedsFaction actual
axiom conscience_fails : ConscienceFails actual
axiom small_means_united : SmallMeansUnited actual
axiom direct_means_small : DirectMeansSmall actual

theorem large_republic_by_liberty : Conclusion actual :=
  rest_of_argument actual
    (faction_from_liberty actual liberty_matters free_minds_differ difference_breeds_faction)
    people_must_rule rights_beat_majorities conscience_fails small_means_united direct_means_small

theorem large_republic_by_property : Conclusion actual :=
  rest_of_argument actual
    (faction_from_property actual abilities_matter property_divides difference_breeds_faction)
    people_must_rule rights_beat_majorities conscience_fails small_means_united direct_means_small

#premises large_republic_by_liberty
#premises large_republic_by_property

/-! ## Which premises are needed? Drop one, keep the rest, and look for a world that escapes. -/

/-- A world with one acceptable regime. Each model below changes this one: a small,
free, popular republic where faction exists and the majority oppresses. -/
def base : World where
  Regime := Unit
  liberty _ := True
  protectsAbilities _ := True
  popular _ := True
  representative _ := True
  large _ := False
  opinionsDiffer _ := True
  interestsDiffer _ := True
  faction _ := True
  majorityCanUnite _ := True
  oppressive _ := True
  acceptable _ := True

/-- Drop both liberty and abilities: a small society where everyone is alike has no faction. -/
theorem need_liberty_or_abilities : ∃ w, PeopleMustRule w ∧ RightsBeatMajorities w ∧
    FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨{ base with
    liberty := fun _ => False, protectsAbilities := fun _ => False
    opinionsDiffer := fun _ => False, interestsDiffer := fun _ => False
    faction := fun _ => False, oppressive := fun _ => False }, ?_⟩
  simp [base, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities, FreeMindsDiffer, PropertyDivides,
    DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited, DirectMeansSmall, Conclusion]

/-- Drop "the people must rule": a small, just monarchy. -/
theorem need_people_must_rule : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧
    RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧
    ConscienceFails w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨{ base with popular := fun _ => False, oppressive := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, RightsBeatMajorities, FreeMindsDiffer,
    PropertyDivides, DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited, DirectMeansSmall,
    Conclusion]

/-- Drop "rights beat majorities": a small republic where whatever the majority wants goes. -/
theorem need_rights : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧
    FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧ ConscienceFails w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨base, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, FreeMindsDiffer, PropertyDivides,
    DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited, DirectMeansSmall, Conclusion]

/-- Drop "difference breeds faction": people differ but don't want to gain at others' expense. -/
theorem need_difference_breeds_faction : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧
    PeopleMustRule w ∧ RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧
    ConscienceFails w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨{ base with faction := fun _ => False, oppressive := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities,
    FreeMindsDiffer, PropertyDivides, ConscienceFails, SmallMeansUnited, DirectMeansSmall,
    Conclusion]

/-- Drop "conscience fails": a small republic whose citizens restrain themselves. -/
theorem need_conscience_fails : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧
    RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧
    SmallMeansUnited w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨{ base with oppressive := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities,
    FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, SmallMeansUnited, DirectMeansSmall,
    Conclusion]

/-- Drop "small means united": a small republic where something else keeps majorities apart. -/
theorem need_small_means_united : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧
    RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧
    ConscienceFails w ∧ DirectMeansSmall w ∧ ¬ Conclusion w := by
  refine ⟨{ base with
    majorityCanUnite := fun _ => False, oppressive := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities,
    FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails, DirectMeansSmall,
    Conclusion]

/-- Drop "direct means small": a large direct democracy. -/
theorem need_direct_means_small : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧
    RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧
    ConscienceFails w ∧ SmallMeansUnited w ∧ ¬ Conclusion w := by
  refine ⟨{ base with
    large := fun _ => True, representative := fun _ => False
    majorityCanUnite := fun _ => False, oppressive := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities,
    FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited,
    Conclusion]

/-! ## What the conclusion doesn't say -/

/-- The argument rules everything else out. It doesn't show that a large republic is acceptable:
every premise can hold in a world where nothing is. -/
theorem nothing_may_be_acceptable : ∃ w, LibertyMatters w ∧ AbilitiesMatter w ∧ PeopleMustRule w ∧
    RightsBeatMajorities w ∧ FreeMindsDiffer w ∧ PropertyDivides w ∧ DifferenceBreedsFaction w ∧
    ConscienceFails w ∧ SmallMeansUnited w ∧ DirectMeansSmall w ∧
    (∃ r, w.large r ∧ w.representative r) ∧ ∀ r, ¬ w.acceptable r := by
  refine ⟨{ base with large := fun _ => True, acceptable := fun _ => False }, ?_⟩
  simp [base, LibertyMatters, AbilitiesMatter, PeopleMustRule, Phrases.OnlyIfThePeopleRule, RightsBeatMajorities,
    FreeMindsDiffer, PropertyDivides, DifferenceBreedsFaction, ConscienceFails, SmallMeansUnited,
    DirectMeansSmall]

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
  says := "Free people disagree, disagreement breeds faction, and in a small country a majority faction can unite and oppress. So any acceptable government is a large republic."
  steps := [
    { verdict := .follows, by_ := ``faction_from_liberty,
      says := "Liberty brings disagreement, and disagreement brings faction." },
    { verdict := .follows, by_ := ``large_republic_by_liberty,
      says := "So an acceptable government is a large republic with faction in it." },
    { verdict := .follows, by_ := ``large_republic_by_property,
      says := "It also follows from protecting unequal property." },
    { verdict := .follows, by_ := ``need_small_means_united,
      says := "It needs the claim that a small country's majority can always unite. Without it, a small republic passes." },
    { verdict := .fails, by_ := ``nothing_may_be_acceptable,
      says := "It rules out everything but a large republic without showing that one is acceptable." }]
  opponent := "A large republic has its own danger: distant officers the people can't call to account (Brutus)."
  endings := [
    .fact "Can a small country's majority always unite?",
    .fact "Can a large republic work at all?",
    .value "Some rights hold even against a majority."]
  adds := [`Phrases.OnlyIfThePeopleRule]

end Federalist10.Whole

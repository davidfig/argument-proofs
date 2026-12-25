import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Federalist10.Whole

/-! The factual premises of `Whole`, broken down. Each theorem proves one of them exactly as
`Whole` states it, from smaller claims. -/

namespace Federalist10.Deeper
open Whole

/-! ## Unequal property divides people -/

axiom UnequalProperty : actual.Regime → Prop
/-- FACT: if unequal abilities are protected, some people end up with more than others. -/
axiom abilities_make_unequal_property : ∀ r, actual.protectsAbilities r → UnequalProperty r
/-- FACT: people with more and people with less want different laws. -/
axiom unequal_property_divides : ∀ r, UnequalProperty r → actual.interestsDiffer r

theorem property_divides_explained : PropertyDivides actual :=
  fun r p => unequal_property_divides r (abilities_make_unequal_property r p)

/-! ## Difference breeds faction -/

/-- A group wants something it can only get at others' expense. -/
axiom GoalCostsOthers : actual.Regime → actual.Group → Prop
/-- FACT: people who agree, or share an interest, form groups and act together. -/
axiom like_join_like : ∀ r, actual.opinionsDiffer r ∨ actual.interestsDiffer r →
  ∃ g, actual.united r g ∧ (actual.sharesPassion r g ∨ actual.sharesInterest r g)
/-- FACT: among the groups that form, some want what they can only get at others' expense. -/
axiom some_goals_clash : ∀ r, (∃ g, actual.united r g ∧ (actual.sharesPassion r g ∨ actual.sharesInterest r g)) →
  ∃ g, actual.united r g ∧ (actual.sharesPassion r g ∨ actual.sharesInterest r g) ∧ GoalCostsOthers r g
/-- FACT: people favor themselves, so what such a group wants goes against others' rights or the common good. -/
axiom people_favor_themselves : ∀ r g, GoalCostsOthers r g →
  actual.againstRights r g ∨ actual.againstCommonGood r g

theorem difference_breeds_faction_explained : DifferenceBreedsFaction actual := fun r d =>
  have ⟨g, u, why, costs⟩ := some_goals_clash r (like_join_like r d)
  ⟨g, u, why, people_favor_themselves r g costs⟩

/-! ## Conscience fails -/

/-- Members of the group feel little personal blame for what it does. -/
axiom BlameSpreadsThin : actual.Regime → actual.Group → Prop
/-- FACT: in a crowd big enough to rule, nobody feels personally to blame. -/
axiom crowds_spread_blame : ∀ r g, actual.majority r g → BlameSpreadsThin r g
/-- FACT: where the people rule, a majority faction that feels no blame gets what it wants. -/
axiom blameless_majorities_abuse : ∀ r g, actual.popular r → actual.Faction r g →
  actual.majority r g → BlameSpreadsThin r g → actual.prevails r g

theorem conscience_fails_explained : ConscienceFails actual :=
  fun r g p m f => blameless_majorities_abuse r g p f m (crowds_spread_blame r g m)

/-! ## In a small society some faction has a majority

With "faction" defined, this needs one more claim than it used to. A small society having a
majority interest isn't enough: that majority has to want something at the others' expense. -/

axiom FewInterests : actual.Regime → Prop
axiom CanFindEachOther : actual.Regime → Prop
/-- FACT: a small society has only a few distinct interests. -/
axiom small_has_few_interests : ∀ r, ¬ actual.large r → FewInterests r
/-- FACT: with few interests, one of them is shared by a majority. -/
axiom few_means_a_majority_interest : ∀ r, FewInterests r →
  ∃ g, actual.majority r g ∧ actual.sharesInterest r g
/-- FACT: in a small society, people who want the same thing can find each other. -/
axiom small_is_close : ∀ r, ¬ actual.large r → CanFindEachOther r
/-- FACT: people who share an interest and can find each other act together. -/
axiom close_interests_unite : ∀ r g, CanFindEachOther r → actual.sharesInterest r g → actual.united r g
/-- FACT: in a small society where there's faction, a majority that shares an interest wants something at
the others' expense: the majority interest is one of the factional ones. Madison assumes this ("When a
majority is included in a faction …") rather than arguing for it, and the argument needs it. -/
axiom majority_interest_wrongs : ∀ r g, ¬ actual.large r → actual.HasFaction r → actual.majority r g →
  actual.sharesInterest r g → actual.againstRights r g ∨ actual.againstCommonGood r g

theorem small_means_united_explained : SmallMeansUnited actual := fun r s f =>
  have ⟨g, most, shares⟩ := few_means_a_majority_interest r (small_has_few_interests r s)
  ⟨g, most, close_interests_unite r g (small_is_close r s) shares, .inr shares,
    majority_interest_wrongs r g s f most shares⟩

/-! ## Direct rule means a small society -/

axiom MeetsInOnePlace : actual.Regime → Prop
/-- FACT: people can only govern directly by meeting in one place. True in 1787, open now. -/
axiom direct_means_meeting : ∀ r, ¬ actual.representative r → MeetsInOnePlace r
/-- FACT: a large society can't meet in one place. -/
axiom large_cannot_meet : ∀ r, MeetsInOnePlace r → ¬ actual.large r

theorem direct_means_small_explained : DirectMeansSmall actual :=
  fun r d => large_cannot_meet r (direct_means_meeting r d)

/-! ## Does variety stop a majority? -/

/-- Having many interests isn't enough: one of them can still be a majority. -/
theorem many_interests_can_include_a_majority :
    ∃ shares : List Nat, shares.sum = 100 ∧ 5 ≤ shares.length ∧ ∃ s ∈ shares, 50 < s :=
  ⟨[60, 10, 10, 10, 10], by decide, by decide, 60, by decide, by decide⟩

/-- Even with no majority interest, a few can trade support and become one. -/
theorem small_factions_can_team_up :
    ∃ a b c d e : Nat, a + b + c + d + e = 100 ∧
      (a ≤ 20 ∧ b ≤ 20 ∧ c ≤ 20 ∧ d ≤ 20 ∧ e ≤ 20) ∧ 50 < a + b + c :=
  ⟨20, 20, 20, 20, 20, by decide, by decide, by decide⟩

/-! ## Do large republics choose better representatives? -/

/-- The arithmetic is right: with the same share of fit people and the same number of seats,
a larger population has more fit people to choose from. -/
theorem more_fit_people (small large fitPerHundred : Nat) (bigger : small < large)
    (some_fit : 0 < fitPerHundred) : small * fitPerHundred < large * fitPerHundred :=
  Nat.mul_lt_mul_of_pos_right bigger some_fit

/-- But having more of them to choose from isn't choosing more of them. -/
theorem available_is_not_chosen :
    ∃ fitSmall chosenSmall fitLarge chosenLarge : Nat, chosenSmall ≤ fitSmall ∧
      chosenLarge ≤ fitLarge ∧ fitSmall < fitLarge ∧ chosenLarge < chosenSmall :=
  ⟨10, 5, 100, 2, by decide, by decide, by decide, by decide⟩

/-! ## The record -/

@[argument] def factsRecord : Argument where
  title := "Under Madison's facts"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  question := "What would have to be true for his facts to be true?"
  says := "Each of his facts follows from smaller ones. Two of his supporting claims don't follow: that variety stops majorities, and that large republics choose better people."
  steps := [
    { verdict := .follows, by_ := ``difference_breeds_faction_explained,
      says := "Like joins like, some goals clash, and people favor themselves. So difference breeds faction." },
    { verdict := .follows, by_ := ``small_means_united_explained,
      says := "In a small country one interest has a majority and its people can find each other. It's a faction only if that majority wants something at the others' expense, a claim the argument needs and doesn't defend." },
    { verdict := .follows, by_ := ``conscience_fails_explained,
      says := "In a crowd nobody feels to blame, so conscience won't stop a majority." },
    { verdict := .fails, by_ := ``many_interests_can_include_a_majority,
      says := "Many interests can still include a majority." },
    { verdict := .fails, by_ := ``small_factions_can_team_up,
      says := "Even with none, a few can team up." },
    { verdict := .fails, by_ := ``available_is_not_chosen,
      says := "Having more good people to choose from isn't choosing more of them." }]
  opponent := "Crowds have consciences too: people in them also hold each other back."
  endings := [
    .fact "Does being in a large majority make people feel less to blame?",
    .fact "Do small societies have only a few interests?",
    .fact "Does a majority that shares an interest always want something at the others' expense?"]

end Federalist10.Deeper

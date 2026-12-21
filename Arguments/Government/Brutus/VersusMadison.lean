import Arguments.Core.Tools
import Arguments.Core.Record

/-! Madison (Federalist 10) against Brutus (Brutus I): where exactly do they disagree?

Each theorem takes its premises as hypotheses, so nothing outside it is assumed. Three cruxes:
1. a fact: where diversity comes from;
2. a meaning: what a representative is;
3. a shared law, aimed at different targets: who the danger is. -/

namespace MadisonVsBrutus

/-! ## Crux 1: where does diversity come from?

Madison: from human nature. "The latent causes of faction are thus sown in the nature of man", so
free people differ at any size. Brutus: from territory. Many climates, productions and interests,
so a small republic can be of one mind. Each needs his own answer, and the two can't both hold. -/

/-- Madison's source and Brutus's together leave no free small republic, which is what Brutus wants. -/
theorem the_sources_conflict (Regime : Type) (Free Large Diverse : Regime → Prop)
    (liberty_breeds_diversity : ∀ r, Free r → Diverse r)   -- Madison
    (small_is_alike : ∀ r, ¬ Large r → ¬ Diverse r) :       -- Brutus
    ∀ r, Free r → Large r := fun r free =>
  Classical.byContradiction fun small => small_is_alike r small (liberty_breeds_diversity r free)

/-- With Madison's source, Brutus's own diversity reason condemns every free government, small too. -/
theorem madison_source_sinks_brutus (Regime : Type) (Free Acts Diverse Acceptable : Regime → Prop)
    (liberty_breeds_diversity : ∀ r, Free r → Diverse r)
    (diversity_paralyses : ∀ r, Diverse r → ¬ Acts r)
    (must_be_free : ∀ r, Acceptable r → Free r)
    (must_act : ∀ r, Acceptable r → Acts r) :
    ∀ r, ¬ Acceptable r := fun r ok =>
  diversity_paralyses r (liberty_breeds_diversity r (must_be_free r ok)) (must_act r ok)

/-- With Brutus's source, Madison's case against small republics fails: a small free republic with
no factions passes every one of Madison's other premises. -/
theorem brutus_source_sinks_madison : ∃ (Free Large Diverse Faction Unites Oppressive Acceptable :
      Unit → Prop),
    -- Brutus's source
    (∀ r, ¬ Large r → ¬ Diverse r) ∧
    -- Madison's other facts and his value
    (∀ r, Faction r → Diverse r) ∧
    (∀ r, ¬ Large r → Unites r) ∧
    (∀ r, Faction r → Unites r → Oppressive r) ∧
    (∀ r, Acceptable r → ¬ Oppressive r) ∧
    -- and yet a small, free republic is fine
    Free () ∧ ¬ Large () ∧ Acceptable () :=
  ⟨fun _ => True, fun _ => False, fun _ => False, fun _ => False, fun _ => True, fun _ => False,
    fun _ => True,
    fun _ _ d => d, fun _ f => f, fun _ _ => trivial, fun _ f _ => f, fun _ _ o => o,
    trivial, fun l => l, trivial⟩

/-! ## Crux 2: what is a representative?

Brutus: a mirror, someone who knows "the minds of their constituents" and, in Brutus III,
resembles them. Madison: a filter, chosen to "refine and enlarge the public views". Brutus's
representation reason needs the mirror; with the filter it fails and nothing else changes. -/

/-- Brutus's reason, with every fact he gives, works with the mirror meaning. -/
theorem mirror_needs_small (Regime : Type)
    (Free Acts Large InPerson RepsKnowMinds TooMany Acceptable : Regime → Prop)
    (mirror : ∀ r, Free r → ¬ InPerson r → RepsKnowMinds r)
    (large_cannot_meet : ∀ r, Large r → ¬ InPerson r)
    (knowing_reps_are_many : ∀ r, Large r → RepsKnowMinds r → TooMany r)
    (too_many_cannot_act : ∀ r, TooMany r → ¬ Acts r)
    (must_be_free : ∀ r, Acceptable r → Free r)
    (must_act : ∀ r, Acceptable r → Acts r) :
    ∀ r, Acceptable r → ¬ Large r := fun r ok large =>
  too_many_cannot_act r
    (knowing_reps_are_many r large (mirror r (must_be_free r ok) (large_cannot_meet r large)))
    (must_act r ok)

/-- Keep all his facts and values, drop the mirror, and a large free republic passes. -/
theorem filter_allows_large : ∃ (Free Acts Large InPerson RepsKnowMinds TooMany Acceptable :
      Unit → Prop),
    (∀ r, Large r → ¬ InPerson r) ∧
    (∀ r, Large r → RepsKnowMinds r → TooMany r) ∧
    (∀ r, TooMany r → ¬ Acts r) ∧
    (∀ r, Acceptable r → Free r) ∧
    (∀ r, Acceptable r → Acts r) ∧
    Large () ∧ Acceptable () :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => False, fun _ => False, fun _ => False,
    fun _ => True,
    fun _ _ i => i, fun _ _ k => k, fun _ t => t.elim, fun _ _ => trivial, fun _ _ => trivial,
    trivial, trivial⟩

/-! ## Crux 3: one law, two targets

Both accept the same law: power nobody can check gets abused. Brutus 29: everyone with power "is
ever disposed to increase it". Madison: a majority with nothing to stop it oppresses. They aim it
differently. Brutus fears the few, officers too far away for the people to check. Madison fears
the many, a majority in a small republic with nothing to stop it. If both are right, neither
plain design passes. -/

theorem both_right_neither_passes (Regime : Type)
    (Large OfficersUnchecked MajorityUnchecked Abused Acceptable : Regime → Prop)
    (law_on_officers : ∀ r, OfficersUnchecked r → Abused r)
    (law_on_majorities : ∀ r, MajorityUnchecked r → Abused r)
    (brutus : ∀ r, Large r → OfficersUnchecked r)
    (madison : ∀ r, ¬ Large r → MajorityUnchecked r)
    (no_abuse : ∀ r, Acceptable r → ¬ Abused r) :
    ∀ r, ¬ Acceptable r := fun r ok =>
  (Classical.em (Large r)).elim
    (fun large => no_abuse r ok (law_on_officers r (brutus r large)))
    (fun small => no_abuse r ok (law_on_majorities r (madison r small)))

/-- The way out keeps both facts but adds a condition to Brutus's: distant officers escape the
people only when nothing else checks them. Add checks on the officers to a large republic, and
it passes. -/
theorem large_with_checks_passes : ∃ (Large OfficerChecks OfficersUnchecked MajorityUnchecked
      Abused Acceptable : Unit → Prop),
    (∀ r, OfficersUnchecked r → Abused r) ∧
    (∀ r, MajorityUnchecked r → Abused r) ∧
    (∀ r, Large r → ¬ OfficerChecks r → OfficersUnchecked r) ∧
    (∀ r, ¬ Large r → MajorityUnchecked r) ∧
    (∀ r, Acceptable r → ¬ Abused r) ∧
    Large () ∧ OfficerChecks () ∧ Acceptable () :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False, fun _ => False, fun _ => True,
    fun _ o => o, fun _ m => m, fun _ _ c => (c trivial).elim, fun _ s => (s trivial).elim,
    fun _ _ a => a, trivial, trivial, trivial⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Where Madison and Brutus really disagree"
  area := `Areas.government
  partOf := some `Bedrock.record
  question := "If both are reasonable, what are they disagreeing about?"
  says := "A fact, a meaning and an aim: where differences come from, what a representative is, and whether to fear the few or the many."
  steps := [
    { verdict := .fails, by_ := ``madison_source_sinks_brutus,
      says := "If differences come from freedom itself, Brutus's reason condemns every free government." },
    { verdict := .fails, by_ := ``brutus_source_sinks_madison,
      says := "If they come from territory, a small free republic can be safe, and Madison's case against it fails." },
    { verdict := .splits, by_ := ``filter_allows_large,
      says := "Drop the idea that a representative is a mirror and Brutus's first reason fails." },
    { verdict := .follows, by_ := ``both_right_neither_passes,
      says := "If both are right about the danger, no plain design passes." },
    { verdict := .follows, by_ := ``large_with_checks_passes,
      says := "Add checks on the officers and a large republic does." }]
  opponent := "They might differ in temperament more than in any claim: one trusts the few and one trusts the many."
  endings := [
    .fact "Do differences come from freedom or from territory?",
    .meaning "Is a representative a mirror or a filter?",
    .value "Is it worse to be ruled by the few or by the many?"]

end MadisonVsBrutus

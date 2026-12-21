import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Voting.Phrases

/-! Madison against Brutus, one level down: the three cruxes in `VersusMadison.lean`, each broken
into smaller pieces. Most pieces turn out to be shared facts read two ways, and most of those reduce
to a question about the world. One piece is left at the bottom that isn't a fact. -/

namespace Cruxes
open Phrases

/-! ## 1a. Is a small republic of one mind?

Madison's danger in a small republic is a majority faction oppressing a minority. Brutus's danger in
a large one is factions clashing until nothing gets done. Both need two or more groups: you can't
oppress or clash with nobody. So in a small republic, safety comes down to whether it's of one mind.
This is the fact that crux 1 was really about. -/

theorem small_is_safe_iff_of_one_mind (Regime : Type) (Small Plural Oppresses : Regime → Prop)
    -- MEANING: to oppress you need someone else to oppress
    (oppression_needs_two : ∀ r, Oppresses r → Plural r)
    -- FACT (Madison): in a small republic, if people differ, a majority faction forms and oppresses
    (small_plural_oppresses : ∀ r, Small r → Plural r → Oppresses r) :
    ∀ r, Small r → (¬ Oppresses r ↔ ¬ Plural r) := fun r small =>
  ⟨fun safe plural => safe (small_plural_oppresses r small plural),
   fun one oppresses => one (oppression_needs_two r oppresses)⟩

/-! ## 1b. Many groups: protection or paralysis?

Both accept the same mechanism: with many groups, a measure needs many of them to go along. Model
it exactly. Each group votes for a measure unless it bears a cost, and a measure passes if most
groups vote for it. Then check what the rule blocks. -/

/-- With the 13 states as the groups: one state's grab at the others' expense fails. Madison is
right about this kind. -/
theorem grab_fails : MostArentHurt (5 :: List.replicate 12 (-1)) = false := by decide

/-- Picking on one group passes, however large the republic and however much it hurts. -/
theorem persecution_passes : MostArentHurt (List.replicate 12 0 ++ [-20]) = true := by decide
theorem persecution_is_net_harm : net (List.replicate 12 0 ++ [-20]) < 0 := by decide

/-- A measure good for the whole that costs most groups a little fails. Brutus is right about
this kind. -/
theorem shared_cost_good_fails : MostArentHurt (List.replicate 6 10 ++ List.replicate 7 (-1)) = false := by
  decide
theorem shared_cost_is_net_good : net (List.replicate 6 10 ++ List.replicate 7 (-1)) > 0 := by
  decide

/-- So the rule doesn't track justice or the public good at all. It tracks how many groups bear
the cost. -/
theorem the_rule_ignores_net_effect :
    (∃ m, MostArentHurt m = true ∧ net m < 0) ∧ (∃ m, MostArentHurt m = false ∧ net m > 0) :=
  ⟨⟨_, persecution_passes, persecution_is_net_harm⟩,
   ⟨_, shared_cost_good_fails, shared_cost_is_net_good⟩⟩

/-! So 1b turns into a question about the world: in a large republic, do unjust measures usually
put their costs on many groups (Madison: then they fail) and needed ones on few? Or do needed
measures usually cost many groups (Brutus: then they fail)? Neither man can win this from the
armchair. The model also finds a gap in Madison: his mechanism never protects a lone
minority that bears the whole cost, *if* groups a measure doesn't touch let it through. If they vote no
instead, it does (`Phrases.bystanders_decide_persecution`). -/

/-! ## 2. Mirror or filter: it comes down to checks

Both agree on the fact: large districts elect the prominent. Madison calls them the "most
diffusive and established characters", Brutus III "the wealthy and the well-known". Brutus (via
Montesquieu) adds that the prominent are a group that can gain at others' expense. Madison himself
grants that "enlightened statesmen will not always be at the helm". Under the law both men accept,
the filter is safe only if the chosen are checked. -/

theorem the_filter_needs_checks (LargeDistricts Prominent CouldGain Checked Abused : Prop)
    -- FACT, both: large districts choose the prominent
    (large_districts_pick_the_prominent : LargeDistricts → Prominent)
    -- FACT (Brutus, Montesquieu): the prominent can gain at others' expense
    (the_prominent_could_gain : Prominent → CouldGain)
    -- LAW, both: a group that could gain and isn't checked abuses
    (power_law : CouldGain → ¬ Checked → Abused) :
    LargeDistricts → ¬ Checked → Abused := fun large unchecked =>
  power_law (the_prominent_could_gain (large_districts_pick_the_prominent large)) unchecked

/-! So crux 2's fact folds into crux 3: are the representatives checked? What's left of crux 2 is
not a fact. See section 4. -/

/-! ## 3. Do the checks stay independent?

Madison's answer to Brutus's distant officers is checks inside the government: "ambition must be
made to counteract ambition" (Federalist 51). Each branch is checked by another. A check works only
if the checker isn't on the same side as the checked. If they're all on one side (one class, one
party), no check works. Brutus's fear that the states will be absorbed is the same failure: the
checker joins the side it was meant to check. -/

theorem one_side_no_checks (Branch : Type) (checker : Branch → Branch)
    (SameSide : Branch → Branch → Prop) (Checked : Branch → Prop)
    (checks_need_opposition : ∀ b, Checked b → ¬ SameSide (checker b) b)
    (all_one_side : ∀ a b, SameSide a b) :
    ∀ b, ¬ Checked b := fun b c => checks_need_opposition b c (all_one_side _ _)

theorem opposed_sides_all_checked (Branch : Type) (checker : Branch → Branch)
    (SameSide : Branch → Branch → Prop) (Checked : Branch → Prop)
    (opposition_checks : ∀ b, ¬ SameSide (checker b) b → Checked b)
    (ambition_counteracts_ambition : ∀ b, ¬ SameSide (checker b) b) :
    ∀ b, Checked b := fun b => opposition_checks b (ambition_counteracts_ambition b)

/-! ## 4. What's left at the bottom: what consent means

Even with every fact settled, one piece remains. Brutus: in a free government the laws are what the
people think, voiced by representatives who know their minds. Madison: the laws serve what the
people need, judged by representatives who "refine and enlarge the public views". A filter that
ever departs from opinion fails Brutus's meaning by definition, whatever good it does. -/

theorem refining_fails_brutus_meaning (Law : Type) (Passed MatchesOpinion : Law → Prop) (Free : Prop)
    -- MEANING (Brutus): free means the laws passed are the people's opinion
    (consent_is_opinion : Free → ∀ l, Passed l → MatchesOpinion l)
    -- what refining is: sometimes passing what the people don't yet think
    (refining : ∃ l, Passed l ∧ ¬ MatchesOpinion l) :
    ¬ Free := fun free =>
  let ⟨l, passed, differs⟩ := refining
  differs (consent_is_opinion free l passed)

/-! ## The record -/

@[argument] def record : Argument where
  title := "One level under Madison and Brutus"
  area := `Areas.government
  partOf := some `MadisonVsBrutus.record
  question := "What do their disagreements come down to?"
  says := "Mostly to questions about the world that neither can win from an armchair. One piece at the bottom, what consent means, isn't a fact."
  steps := [
    { verdict := .follows, by_ := ``small_is_safe_iff_of_one_mind,
      says := "In a small republic, safety comes down to whether it's of one mind." },
    { verdict := .follows, by_ := ``the_rule_ignores_net_effect,
      says := "With many groups, what passes depends on how many bear the cost, not on justice." },
    { verdict := .follows, by_ := ``the_filter_needs_checks,
      says := "Choosing the prominent is safe only if they're checked." },
    { verdict := .follows, by_ := ``one_side_no_checks,
      says := "If everyone is on one side, no check works." },
    { verdict := .undecided, by_ := ``refining_fails_brutus_meaning,
      says := "If free means the laws are the people's opinion, a representative who improves on it ends freedom." }]
  opponent := "Voters aren't fixed in their opinions. Representatives can persuade them, and then a filter and a mirror agree."
  endings := [
    .fact "Do unjust measures usually cost many groups, or few?",
    .fact "Do the branches of government stay rivals?",
    .meaning "Is consent about what people think, or what they need?"]
  adds := [`Phrases.MostArentHurt]
  stage := .dug

end Cruxes

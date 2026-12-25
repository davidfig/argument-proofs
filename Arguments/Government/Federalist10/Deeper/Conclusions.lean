import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Government.Federalist10.Deeper.Facts
import Arguments.Government.Federalist10.Deeper.Values

/-! The conclusion again, from the bottom level. -/

namespace Federalist10.Deeper
open Whole

/-- Everything but the values. -/
theorem from_values (people : PeopleMustRule actual) (rights : RightsBeatMajorities actual) :
    Conclusion actual :=
  rest_of_argument actual
    (faction_from_liberty actual (liberty_from_say people) free_minds_differ
      difference_breeds_faction_explained)
    people rights common_good_first conscience_fails_explained small_means_united_explained
    direct_means_small_explained

/-- Equal standing, plus the common good. With faction defined Madison's way, equal standing alone
no longer reaches far enough: it covers rights, not the common good. -/
theorem large_republic_from_equality : Conclusion actual :=
  from_values people_from_equality rights_from_equality

/-- Protection from abuse, plus the common good. -/
theorem large_republic_from_protection : Conclusion actual :=
  from_values people_from_protection rights_from_protection

#premises large_republic_from_equality
#premises large_republic_from_protection

/-! ## Closing the gap: the least bad choice

`Whole` rules out everything but a large republic without showing that one is acceptable.
Comparing regimes avoids that, and is closer to how Madison writes. -/

/-- How much oppression to expect. -/
axiom Danger : actual.Regime → Nat
axiom Best : actual.Regime → Prop
/-- VALUE: the best regime is one where the people rule. -/
axiom best_is_popular : ∀ r, Best r → actual.popular r
/-- VALUE: among those, the best has the least oppression to expect. -/
axiom best_is_safest : ∀ r s, Best r → actual.popular s → Danger r ≤ Danger s
/-- FACT: a large society where the people rule is possible. -/
axiom large_is_possible : ∃ r, actual.popular r ∧ actual.large r
/-- FACT: where the people rule, a large society has less oppression to expect than any small one. -/
axiom large_is_safer : ∀ r s, actual.popular r → actual.large r → actual.popular s →
  ¬ actual.large s → Danger r < Danger s

theorem best_is_large (r : actual.Regime) (b : Best r) : actual.large r :=
  Classical.byContradiction fun small =>
    have ⟨l, popular, large⟩ := large_is_possible
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (large_is_safer l r popular large (best_is_popular r b) small)
      (best_is_safest r l b popular))

#premises best_is_large

/-! ## Is blocking a majority the safe choice? -/

/-- Not always: blocking change keeps things as they are. If they're already unjust, blocking a
just majority keeps the injustice. -/
theorem blocking_is_not_neutral :
    ¬ ∀ (Situation : Type) (just : Situation → Prop) (now after : Situation),
      just after → just now := by
  intro h
  exact absurd (h Bool (· = true) false true rfl) (by decide)

/-! ## The record -/

@[argument] def conclusionsRecord : Argument where
  title := "The conclusion, from the bottom"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  question := "Does the whole argument still stand on the smaller pieces?"
  says := "Yes, from either of two values plus the common good. Once faction means what Madison says, neither value seems to cover a majority that harms everyone's long-run good without wronging anyone in particular. A version that asks only for the best government available closes a gap in the original."
  steps := [
    { verdict := .follows, by_ := ``large_republic_from_equality,
      says := "Equal standing gives the people's rule and rights; the common good has to be added." },
    { verdict := .follows, by_ := ``large_republic_from_protection,
      says := "So does protection from abuse, with the same addition." },
    { verdict := .follows, by_ := ``best_is_large,
      says := "If large is safer and possible, the best government is large." },
    { verdict := .fails, by_ := ``blocking_is_not_neutral,
      says := "Blocking a majority isn't the safe choice when things are already unjust." }]
  opponent := "If things are already unjust, a government built to block majorities keeps them that way."
  endings := [
    .fact "Is a large society where the people rule possible?"]

end Federalist10.Deeper

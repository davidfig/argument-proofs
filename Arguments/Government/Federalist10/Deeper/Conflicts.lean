import Arguments.Core.Tools
import Arguments.Core.Record

/-! Places where premises in or near Madison's argument can't all be held together. -/

namespace Federalist10.Deeper.Conflicts

/-- Madison says protecting people's abilities is the first object of government. Read as being
about every person, that can't be squared with accepting a Union that allowed slavery. -/
theorem slavery (Regime Person : Type) (acceptable : Regime → Prop)
    (protectsAbilitiesOf enslaves : Regime → Person → Prop) (union : Regime)
    (first_object : ∀ r, acceptable r → ∀ p, protectsAbilitiesOf r p)
    (slavery_denies_abilities : ∀ r p, enslaves r p → ¬ protectsAbilitiesOf r p)
    (union_allowed_slavery : ∃ p, enslaves union p)
    (union_acceptable : acceptable union) : False :=
  have ⟨p, enslaved⟩ := union_allowed_slavery
  slavery_denies_abilities union p enslaved (first_object union union_acceptable p)

/-- "No one may judge their own case" can't be strict: laws about rights and property affect
everyone, and someone has to decide them. It has to become "the less interested, the better". -/
theorem no_neutral_judge (Person Question : Type) (decides affected : Person → Question → Prop)
    (rights : Question)
    (no_one_judges_their_own_case : ∀ p q, decides p q → ¬ affected p q)
    (everyone_is_affected : ∀ p, affected p rights)
    (someone_decides : ∃ p, decides p rights) : False :=
  have ⟨p, d⟩ := someone_decides
  no_one_judges_their_own_case p rights d (everyone_is_affected p)

/-- Suppose a regime must be safe even when conscience fails. If a majority in a large republic
could ever unite behind a faction, that standard rules the large republic out too. -/
theorem strict_safety_rules_out_large_republics (Regime : Type)
    (acceptable large couldOppress : Regime → Prop)
    (must_be_safe_without_conscience : ∀ r, acceptable r → ¬ couldOppress r)
    (large_republics_could_oppress : ∀ r, large r → couldOppress r) :
    ∀ r, large r → ¬ acceptable r :=
  fun r l a => must_be_safe_without_conscience r a (large_republics_could_oppress r l)

/-! ## The record -/

@[argument] def record : Argument where
  title := "What Madison can't hold together"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Which of his premises can't all be true?"
  says := "Three sets of claims in or near his argument contradict themselves if they're taken strictly."
  steps := [
    { verdict := .fails, by_ := ``slavery,
      says := "Protecting everyone's abilities can't be squared with a Union that allowed slavery." },
    { verdict := .fails, by_ := ``no_neutral_judge,
      says := "\"No one may judge their own case\" can't be strict: laws about rights affect everyone who could decide them." },
    { verdict := .fails, by_ := ``strict_safety_rules_out_large_republics,
      says := "If no risk is allowed, a large republic is ruled out too." }]
  opponent := "He never meant them strictly. He says a large republic is better, not perfect."
  endings := [
    .value "Whose abilities was government for?",
    .proved "Taken strictly, each set contradicts itself."]

end Federalist10.Deeper.Conflicts

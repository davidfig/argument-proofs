import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Premises
import Arguments.Areas.Government.Phrases

/-!
Breaking down a value from `Detailed`: "losing political life is worse than faction."

"Political life" is read here as: people have a say in how they're governed. They can speak,
organize, and remove whoever governs them. Madison doesn't define it, and the reasons below are
ones that could support him, not ones he gives.
-/

namespace Federalist10.PoliticalLife

axiom Regime : Type
axiom Group : Type
/-- People can speak, organize, and remove whoever governs them. -/
axiom HaveSay : Regime → Prop
axiom Rules : Group → Regime → Prop
axiom SharesInterest : Group → Prop
/-- The group harms other people's rights in this regime. -/
axiom Abuses : Group → Regime → Prop
/-- When someone is abused, there's a way to put a stop to it. -/
axiom Correctable : Regime → Prop
axiom Worse : Regime → Regime → Prop

/-- FACT: where people have no say, some group with its own interests rules. -/
axiom someone_rules : ∀ r, ¬ HaveSay r → ∃ g, Rules g r ∧ SharesInterest g
/-- FACT: rulers nobody can remove end up abusing others. -/
axiom unchecked_rulers_abuse : ∀ r g, ¬ HaveSay r → Rules g r → Abuses g r
/-- FACT: without a say, people can't put a stop to abuse. -/
axiom no_say_no_correction : ∀ r, ¬ HaveSay r → ¬ Correctable r
/-- FACT: with a say, they can, even when there's faction. -/
axiom say_allows_correction : ∀ r, HaveSay r → Correctable r
/-- VALUE: abuse you can't stop is worse than abuse you can. -/
axiom unstoppable_abuse_is_worse :
  ∀ r s, (∃ g, Abuses g r) → ¬ Correctable r → Correctable s → Worse r s

/-- The original value, now with reasons: having no say is worse than having a say, faction
and all. -/
theorem losing_say_is_worse (r s : Regime) (none : ¬ HaveSay r) (say : HaveSay s) : Worse r s := by
  have ⟨g, rules, _⟩ := someone_rules r none
  exact unstoppable_abuse_is_worse r s ⟨g, unchecked_rulers_abuse r g none rules⟩
    (no_say_no_correction r none) (say_allows_correction s say)

#premises losing_say_is_worse

-- Madison's "faction" is `Phrases.GroupThatAbuses`. Here the rulers are united by ruling together, share an
-- interest, and abuse others' rights.

/-- Taking away people's say doesn't end faction. It puts one in charge. -/
theorem taking_away_say_leaves_a_faction (r : Regime) (none : ¬ HaveSay r) :
    ∃ g, Rules g r ∧
      Phrases.GroupThatAbuses (Rules · r) (fun _ => False) SharesInterest (Abuses · r) (fun _ => False) g :=
  have ⟨g, rules, shares⟩ := someone_rules r none
  ⟨g, rules, rules, .inr shares, .inl (unchecked_rulers_abuse r g none rules)⟩

#premises taking_away_say_leaves_a_faction

/-- The kind ruler: if rulers nobody can remove needn't abuse anyone, the other reasons don't
make having no say worse. Regime `false` has a kind ruler and no say; `true` has a say. -/
theorem kind_ruler_breaks_it :
    ¬ ∀ (haveSay abuse correctable : Bool → Prop) (worse : Bool → Bool → Prop),
      (∀ r, ¬ haveSay r → ¬ correctable r) → (∀ r, haveSay r → correctable r) →
      (∀ r s, abuse r → ¬ correctable r → correctable s → worse r s) →
      ∀ r s, ¬ haveSay r → haveSay s → worse r s := by
  intro h
  exact h (· = true) (fun _ => False) (· = true) (fun _ _ => False)
    (fun _ n => n) (fun _ y => y) (fun _ _ a => a.elim) false true (by decide) rfl

/-! ## Three routes to the same value

Each route has facts and a value. The tests keep every value and change only the facts. -/

structure Setting where
  Regime : Type
  haveSay : Regime → Prop
  /-- Those who govern abuse people. -/
  abused : Regime → Prop
  stoppable : Regime → Prop
  /-- People agreed to be governed this way. -/
  consented : Regime → Prop
  /-- People develop judgment by governing themselves. -/
  grow : Regime → Prop
  worse : Regime → Regime → Prop

/-- Having no say is worse than having one. -/
def Target (s : Setting) := ∀ r t, ¬ s.haveSay r → s.haveSay t → s.worse r t

def ProtectionFacts (s : Setting) :=
  (∀ r, ¬ s.haveSay r → s.abused r ∧ ¬ s.stoppable r) ∧ ∀ r, s.haveSay r → s.stoppable r
/-- Abuse you can't stop is worse than abuse you can. -/
def ProtectionValue (s : Setting) :=
  ∀ r t, s.abused r → ¬ s.stoppable r → s.stoppable t → s.worse r t

def EqualityFacts (s : Setting) :=
  (∀ r, ¬ s.haveSay r → ¬ s.consented r) ∧ ∀ r, s.haveSay r → s.consented r
/-- Being ruled without your consent is worse than being ruled with it. -/
def EqualityValue (s : Setting) := ∀ r t, ¬ s.consented r → s.consented t → s.worse r t

def GrowthFacts (s : Setting) :=
  (∀ r, ¬ s.haveSay r → ¬ s.grow r) ∧ ∀ r, s.haveSay r → s.grow r
/-- A life where people don't develop their judgment is worse than one where they do. -/
def GrowthValue (s : Setting) := ∀ r t, ¬ s.grow r → s.grow t → s.worse r t

theorem by_protection (s : Setting) (f : ProtectionFacts s) (v : ProtectionValue s) : Target s :=
  fun r t none say => v r t (f.1 r none).1 (f.1 r none).2 (f.2 t say)
theorem by_equality (s : Setting) (f : EqualityFacts s) (v : EqualityValue s) : Target s :=
  fun r t none say => v r t (f.1 r none) (f.2 t say)
theorem by_growth (s : Setting) (f : GrowthFacts s) (v : GrowthValue s) : Target s :=
  fun r t none say => v r t (f.1 r none) (f.2 t say)

/-- `false` has no say, `true` has one. All three routes work here; each test changes one thing. -/
def usual : Setting where
  Regime := Bool
  haveSay r := r = true
  abused r := r = false
  stoppable r := r = true
  consented r := r = true
  grow r := r = true
  worse r t := r = false ∧ t = true

/-- A reliably kind ruler defeats protection. Equality and growth still stand. -/
theorem kind_ruler : ∃ s, ¬ ProtectionFacts s ∧ ProtectionValue s ∧
    (EqualityFacts s ∧ EqualityValue s) ∧ (GrowthFacts s ∧ GrowthValue s) := by
  refine ⟨{ usual with abused := fun _ => False }, ?_⟩
  simp [usual, ProtectionFacts, ProtectionValue, EqualityFacts, EqualityValue, GrowthFacts,
    GrowthValue]

/-- Everyone freely agreeing to be ruled defeats equality. Protection and growth still stand. -/
theorem willing_subjects : ∃ s, ¬ EqualityFacts s ∧ EqualityValue s ∧
    (ProtectionFacts s ∧ ProtectionValue s) ∧ (GrowthFacts s ∧ GrowthValue s) := by
  refine ⟨{ usual with consented := fun _ => True }, ?_⟩
  simp [usual, ProtectionFacts, ProtectionValue, EqualityFacts, EqualityValue, GrowthFacts,
    GrowthValue]

/-- People growing just as well without politics defeats growth. Protection and equality stand. -/
theorem growing_without_politics : ∃ s, ¬ GrowthFacts s ∧ GrowthValue s ∧
    (ProtectionFacts s ∧ ProtectionValue s) ∧ (EqualityFacts s ∧ EqualityValue s) := by
  refine ⟨{ usual with grow := fun _ => True }, ?_⟩
  simp [usual, ProtectionFacts, ProtectionValue, EqualityFacts, EqualityValue, GrowthFacts,
    GrowthValue]

/-- All three at once: a kind ruler, willing subjects, and people who grow anyway. Someone who
still says having no say is worse holds it as bedrock, or has a fourth reason. -/
theorem bedrock_test : ∃ s, ProtectionValue s ∧ EqualityValue s ∧ GrowthValue s ∧ ¬ Target s := by
  refine ⟨{ usual with
    abused := fun _ => False, consented := fun _ => True, grow := fun _ => True
    worse := fun _ _ => False }, ?_⟩
  simp [usual, ProtectionValue, EqualityValue, GrowthValue, Target]

/-! ## The record -/

@[argument] def record : Argument where
  title := "Why is having no say worse than faction?"
  area := `Areas.government
  partOf := some `Federalist10.Detailed.record
  question := "What's under \"losing political life is worse than faction\"?"
  says := "Three separate reasons lead there: protection from abuse, being ruled only with your consent, and growing by governing yourself. Each can be defeated without touching the others."
  steps := [
    { verdict := .follows, by_ := ``losing_say_is_worse,
      says := "Without a say you can't stop abuse, and abuse you can't stop is worse." },
    { verdict := .follows, by_ := ``taking_away_say_leaves_a_faction,
      says := "Taking away people's say doesn't end faction. It puts one in charge." },
    { verdict := .fails, by_ := ``kind_ruler_breaks_it,
      says := "A reliably kind ruler defeats the reason from protection..." },
    { verdict := .follows, by_ := ``kind_ruler,
      says := "...but not the other two." },
    { verdict := .undecided, by_ := ``bedrock_test,
      says := "With a kind ruler, willing subjects and people who grow anyway, someone who still objects has reached bedrock, or has a fourth reason." }]
  opponent := "If the ruler is kind, the subjects are willing and people flourish, nothing is missing."
  endings := [
    .value "Is having no say bad in itself?"]
  adds := [`Phrases.GroupThatAbuses]
  stage := .dug

end Federalist10.PoliticalLife

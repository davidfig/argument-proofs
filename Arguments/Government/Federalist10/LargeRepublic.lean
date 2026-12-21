import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Weigh
import Arguments.Areas.Government.Phrases

/-!
Federalist No. 10, second half: why a large republic, read two ways.

`Whole.lean` states the size premise as all or nothing: in a small society a majority can always
unite, and when it can, it oppresses. Madison doesn't write that. He writes "probably", "more
frequently" and "less probable", and ends on a comparison: a large republic has the same
advantage over a small one that a republic has over a democracy.

Here each regime has a `risk`: the chance, in percent, that a majority shares a motive to invade
others' rights, finds its strength and acts on it. The size premise and the standard a regime
must meet each get two readings. Which one you pick decides whether the conclusion depends on a
large republic being workable at all, which is the premise Brutus No. 1 attacks.
-/

namespace Federalist10.LargeRepublic

/-- One way things could be. -/
structure World where
  Regime : Type
  /-- The people rule, directly or through representatives. -/
  popular : Regime → Prop
  large : Regime → Prop
  /-- Chance, in percent, that a majority faction forms, finds its strength and oppresses. -/
  risk : Regime → Nat
  acceptable : Regime → Prop

/-- What the size premise and the standard mean. -/
structure Reading where
  /-- "the more easily will they concert and execute their plans of oppression" -/
  sizeEffect : World → Prop
  /-- "To secure the public good and private rights against the danger of such a faction" -/
  standard : (w : World) → w.Regime → Prop

/-! ## The two readings of each part -/

/-- All or nothing, as `Whole.lean` has it: a small popular government is certain to oppress. -/
def certain (w : World) : Prop := ∀ x, w.popular x → ¬ w.large x → w.risk x = 100

/-- A comparison, as the text has it: "the fewer probably will be the distinct parties and
interests composing it; the fewer the distinct parties and interests, the more frequently will a
majority be found of the same party". A large popular government is less risky than a small one. -/
def comparative (w : World) : Prop :=
  ∀ x y, w.popular x → w.popular y → w.large x → ¬ w.large y → w.risk x < w.risk y

/-- "To secure the public good and private rights against the danger" taken strictly: no risk at all. -/
def safe (w : World) (x : w.Regime) : Prop := w.risk x = 0

/-- The best available: at least as safe as any popular government. Madison's own conclusion is
framed this way: "the same advantage which a republic has over a democracy, in controlling the
effects of faction, is enjoyed by a large over a small republic". -/
def safest (w : World) (x : w.Regime) : Prop := ∀ y, w.popular y → w.risk x ≤ w.risk y

/-- The size premise all or nothing, the standard strict. Roughly how `Whole.lean` reads it. -/
def asFormalized : Reading := { sizeEffect := certain, standard := safe }
/-- All or nothing, but only the best available is demanded. -/
def certainButBest : Reading := { sizeEffect := certain, standard := safest }
/-- A comparison, with a strict standard. -/
def comparativeButStrict : Reading := { sizeEffect := comparative, standard := safe }
/-- A comparison, with the best available demanded: closest to the words on the page. -/
def asWritten : Reading := { sizeEffect := comparative, standard := safest }

/-! ## Premises -/

/-- VALUE: "to preserve the spirit and the form of popular government" -/
def PopularOnly (w : World) := Phrases.OnlyIfThePeopleRule w.acceptable w.popular

/-- VALUE: an acceptable government meets the standard. "To secure the public good and private
rights against the danger of such a faction" -/
def MeetsStandard (r : Reading) (w : World) := ∀ x, w.acceptable x → r.standard w x

/-- FACT: "The smaller the society, the fewer probably will be the distinct parties and interests
composing it" -/
def SizeMatters (r : Reading) (w : World) := r.sizeEffect w

/-- FACT, and the one Brutus No. 1 denies: a large popular government can exist at all. Madison
assumes it: "the greater number of citizens and extent of territory which may be brought within
the compass of republican than of democratic government" -/
def LargeIsWorkable (w : World) := ∃ y, w.popular y ∧ w.large y

/-- Any acceptable government is large. -/
def Conclusion (w : World) := ∀ x, w.acceptable x → w.large x

/-- The argument, under reading `r`. -/
def Follows (r : Reading) : Prop :=
  ∀ w, PopularOnly w → LargeIsWorkable w → SizeMatters r w → MeetsStandard r w → Conclusion w

/-! ## What follows under each reading -/

theorem asFormalized_follows : Follows asFormalized := by
  intro w people _workable size standard x a
  apply Classical.byContradiction
  intro small
  have h100 : w.risk x = 100 := size x (people x a) small
  have h0 : w.risk x = 0 := standard x a
  omega

theorem comparativeButStrict_follows : Follows comparativeButStrict := by
  intro w people workable size standard x a
  apply Classical.byContradiction
  intro small
  have ⟨y, py, ly⟩ := workable
  have hlt : w.risk y < w.risk x := size y x py (people x a) ly small
  have h0 : w.risk x = 0 := standard x a
  omega

theorem asWritten_follows : Follows asWritten := by
  intro w people workable size standard x a
  apply Classical.byContradiction
  intro small
  have ⟨y, py, ly⟩ := workable
  have hlt : w.risk y < w.risk x := size y x py (people x a) ly small
  have hle : w.risk x ≤ w.risk y := standard x a y py
  omega

/-- A small and a large republic, both certain to oppress. The small one is as safe as anything
available, so on this reading it's acceptable. -/
def everythingFails : World where
  Regime := Bool  -- true is the large one
  popular _ := True
  large b := b = true
  risk _ := 100
  acceptable b := b = false

theorem certainButBest_fails : ¬ Follows certainButBest := by
  intro h
  have := h everythingFails (fun _ _ => trivial) ⟨true, trivial, rfl⟩
    (fun _ _ _ => rfl) (fun _ _ _ _ => Nat.le_refl _) false rfl
  exact Bool.noConfusion this

#readings Follows
#premises asFormalized_follows
#premises asWritten_follows
#quotes "sources/federalist10.txt"

/-! ## Weighing the readings

The levels are made up, to show the method. The all-or-nothing size premise gets a lower
level than the comparative one, since "always" claims more than "more often". -/

#weigh asWritten_follows with [PopularOnly := veryLikely,
  LargeIsWorkable := tossUp .. likely, SizeMatters := likely, MeetsStandard := veryLikely]
#weigh asFormalized_follows with [PopularOnly := veryLikely,
  LargeIsWorkable := tossUp .. likely, SizeMatters := doubtful, MeetsStandard := veryLikely]

/-! ## Under the readings that follow, is "a large republic is workable" needed? -/

/-- A world with no large popular government, and a small one with no risk. -/
def onlySmall : World where
  Regime := Unit
  popular _ := True
  large _ := False
  risk _ := 0
  acceptable _ := True

/-- On the comparative reading, drop "a large republic is workable" and the conclusion fails:
the comparison is empty when there's nothing large to compare with. -/
theorem asWritten_needs_workable : ∃ w, PopularOnly w ∧ SizeMatters asWritten w ∧
    MeetsStandard asWritten w ∧ ¬ Conclusion w := by
  refine ⟨onlySmall, fun _ _ => trivial, fun _ _ _ _ h _ => h.elim, ?_, ?_⟩
  · intro _ _ _ _; exact Nat.le_refl _
  · intro h; exact h () trivial

theorem comparativeButStrict_needs_workable : ∃ w, PopularOnly w ∧
    SizeMatters comparativeButStrict w ∧ MeetsStandard comparativeButStrict w ∧ ¬ Conclusion w := by
  refine ⟨onlySmall, fun _ _ => trivial, fun _ _ _ _ h _ => h.elim, fun _ _ => rfl, ?_⟩
  intro h; exact h () trivial

/-! ## What the formalized reading gets by being strict

On `asFormalized`, the conclusion holds even if no large republic could work: it only rules small
ones out. Then nothing popular may be acceptable at all, which `Whole.nothing_may_be_acceptable`
already noticed. On `asWritten`, the conclusion is a real recommendation, and it rests on a premise
the formalized reading never needed: the one Brutus spends his first essay denying. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Why large, on Madison's own words"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Is a small republic certain to oppress, or only more likely to?"
  says := "Madison compares: a large republic is less likely to oppress. Read that way, his conclusion depends on a large republic being workable, which is the premise Brutus denies."
  steps := [
    { verdict := .follows, by_ := ``asWritten_follows,
      says := "On the words as written it follows, if a large republic can work." },
    { verdict := .breaks, by_ := ``asWritten_needs_workable,
      says := "Without that premise it fails, so the earlier all-or-nothing version hid what the argument needs." },
    { verdict := .follows, by_ := ``asFormalized_follows,
      says := "All or nothing, it follows without that premise, but only by ruling small republics out." },
    { verdict := .fails, by_ := ``certainButBest_fails,
      says := "If small republics always oppress and only the best available is asked for, it fails." }]
  opponent := "One free government over a country this large can't work (Brutus)."
  endings := [
    .fact "Can a large popular government work?",
    .meaning "Does an acceptable government have to be safe, or only the safest available?"]
  stage := .dug

end Federalist10.LargeRepublic

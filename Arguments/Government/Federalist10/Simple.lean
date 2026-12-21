import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Weigh

/-!
Federalist No. 10, first pass: why faction must be handled by controlling its effects.

The translation is part of the proof. A `World` says which ways of governing have which
properties. A `Reading` says what Madison's disputed words mean, each next to the passage it
translates. The argument is stated once, for any reading, and each theorem names the reading it
is about. `#quotes` checks every quoted passage against the text in `sources/federalist10.txt`.
-/

namespace Federalist10.Simple

/-- One way things could be. -/
structure World where
  /-- A way of governing, including whatever is done about faction. -/
  Way : Type
  cures : Way → Prop
  removesCauses : Way → Prop
  controlsEffects : Way → Prop
  destroysLiberty : Way → Prop
  uniformOpinions : Way → Prop
  /-- It can be done. -/
  possible : Way → Prop
  /-- It may be done. -/
  acceptable : Way → Prop

/-- What Madison's three verdicts mean. -/
structure Reading where
  /-- "it could not be less folly to abolish liberty" -/
  folly : (w : World) → w.Way → Prop
  /-- "The second expedient is as impracticable as the first would be unwise." -/
  impracticable : (w : World) → w.Way → Prop
  /-- "the CAUSES of faction cannot be removed" -/
  cannot : (w : World) → w.Way → Prop

/-! ## Readings -/

/-- Each word at its plain meaning: folly is unacceptable, impracticable and cannot are impossible.
This is how a reader who doesn't stop to think takes it. -/
def literal : Reading where
  folly w m := ¬ w.acceptable m
  impracticable w m := ¬ w.possible m
  cannot w m := ¬ w.possible m

/-- "Cannot" means "cannot acceptably". Madison's own objection to the first way is about
acceptability, not possibility: "It could never be more truly said than of the first remedy, that
it was worse than the disease." -/
def charitable : Reading where
  folly w m := ¬ w.acceptable m
  impracticable w m := ¬ w.possible m
  cannot w m := ¬ (w.possible m ∧ w.acceptable m)

/-- "Folly" read as impossible too, so "cannot" can keep its plain meaning. The argument then
follows, but at the cost of a premise that's false: tyrannies destroy liberty all the time. -/
def strong : Reading where
  folly w m := ¬ w.possible m
  impracticable w m := ¬ w.possible m
  cannot w m := ¬ w.possible m

/-! ## Premises -/

/-- "There are two methods of curing the mischiefs of faction: the one, by removing its causes;
the other, by controlling its effects." -/
def TwoCures (w : World) := ∀ m, w.cures m → w.removesCauses m ∨ w.controlsEffects m

/-- "There are again two methods of removing the causes of faction: the one, by destroying the
liberty which is essential to its existence; the other, by giving to every citizen the same
opinions, the same passions, and the same interests." -/
def TwoWaysToRemove (w : World) :=
  ∀ m, w.removesCauses m → w.destroysLiberty m ∨ w.uniformOpinions m

/-- VALUE, on most readings: "it could not be less folly to abolish liberty" -/
def FirstIsFolly (r : Reading) (w : World) := ∀ m, w.destroysLiberty m → r.folly w m

/-- FACT: "As long as the reason of man continues fallible, and he is at liberty to exercise it,
different opinions will be formed." -/
def SecondIsImpracticable (r : Reading) (w : World) :=
  ∀ m, w.uniformOpinions m → r.impracticable w m

/-- "The inference to which we are brought is, that the CAUSES of faction cannot be removed, and
that relief is only to be sought in the means of controlling its EFFECTS." -/
def Conclusion (r : Reading) (w : World) :=
  (∀ m, w.removesCauses m → r.cannot w m) ∧
  (∀ m, w.cures m → ¬ r.cannot w m → w.controlsEffects m)

/-- The argument: in every world where the premises hold, so does the conclusion. -/
def Follows (r : Reading) : Prop :=
  ∀ w, TwoCures w → TwoWaysToRemove w → FirstIsFolly r w → SecondIsImpracticable r w →
    Conclusion r w

/-! ## What follows under each reading -/

theorem charitable_follows : Follows charitable := by
  intro w cures ways folly impr
  have cannot : ∀ m, w.removesCauses m → ¬ (w.possible m ∧ w.acceptable m) := by
    intro m hm ⟨hp, ha⟩
    cases ways m hm with
    | inl h => exact folly m h ha
    | inr h => exact impr m h hp
  refine ⟨cannot, fun m hc hn => ?_⟩
  cases cures m hc with
  | inl h => exact absurd (cannot m h) hn
  | inr h => exact h

theorem strong_follows : Follows strong := by
  intro w cures ways folly impr
  have cannot : ∀ m, w.removesCauses m → ¬ w.possible m := by
    intro m hm
    cases ways m hm with
    | inl h => exact folly m h
    | inr h => exact impr m h
  refine ⟨cannot, fun m hc hn => ?_⟩
  cases cures m hc with
  | inl h => exact absurd (cannot m h) hn
  | inr h => exact h

/-- Tyranny is possible but unacceptable. Every premise holds on the literal reading, and the
causes of faction can still be removed. -/
def tyranny : World where
  Way := Unit
  cures _ := True
  removesCauses _ := True
  controlsEffects _ := False
  destroysLiberty _ := True
  uniformOpinions _ := False
  possible _ := True
  acceptable _ := False

theorem literal_fails : ¬ Follows literal := by
  intro h
  have ⟨cannot, _⟩ := h tyranny (fun _ _ => Or.inl trivial) (fun _ _ => Or.inl trivial)
    (fun _ _ hacc => hacc) (fun _ hu => hu.elim)
  exact cannot () trivial trivial

/-- The charitable conclusion is weaker than the literal one: whatever is impossible is also
impossible to do acceptably, not the other way round. -/
theorem charitable_is_weaker (w : World) (m : w.Way) :
    literal.cannot w m → charitable.cannot w m :=
  fun h ⟨hp, _⟩ => h hp

#readings Follows
#premises charitable_follows
#quotes "sources/federalist10.txt"

/-! Weighing the two readings that follow, with made-up levels. On the strong reading,
"folly" means impossible, so `FirstIsFolly` claims tyranny can't happen: doubtful. -/

#weigh charitable_follows with [TwoCures := veryLikely, TwoWaysToRemove := likely,
  FirstIsFolly := veryLikely, SecondIsImpracticable := likely]
#weigh strong_follows with [TwoCures := veryLikely, TwoWaysToRemove := likely,
  FirstIsFolly := doubtful, SecondIsImpracticable := likely]

/-! ## The record -/

@[argument] def record : Argument where
  title := "Faction can't be removed, only controlled"
  area := `Areas.government
  partOf := some `Federalist10.Whole.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Can the causes of faction be removed?"
  says := "There are two ways to remove them. One is folly and the other is impracticable, so relief can come only from controlling the effects."
  steps := [
    { verdict := .fails, by_ := ``literal_fails,
      says := "Take every word at its plain meaning and it doesn't follow: destroying liberty is folly, and still possible." },
    { verdict := .follows, by_ := ``charitable_follows,
      says := "Read \"cannot\" as \"cannot acceptably\" and it does." },
    { verdict := .follows, by_ := ``strong_follows,
      says := "Read \"folly\" as \"impossible\" and it does too, but that's false: tyrannies destroy liberty all the time." },
    { verdict := .follows, by_ := ``charitable_is_weaker,
      says := "The reading that works says less than the words do." }]
  opponent := "There's a third way to deal with faction: leave the question to each person, so there's nothing to fight over."
  endings := [
    .meaning "What did Madison mean by \"cannot\"?"]
  stage := .dug

end Federalist10.Simple

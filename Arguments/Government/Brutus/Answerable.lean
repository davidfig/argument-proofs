import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Governing.Account.Phrases
import Arguments.Government.Brutus.One

/-! Brutus's fourth reason, "the great officers … would soon become above the control of the
people", read through `Phrases.CalledToAccount`.

In ¶26 and ¶28 he doesn't say the people would have no right to remove their officers. He says
removal would be "extremely difficult", for two reasons: they wouldn't know what the officers did,
and people far apart "could not act in concert". The rule for removing a ruler doesn't come into it.
So on this reading he doesn't deny what the Governing area found, that the rule doesn't depend on
size. He points at what the rule takes for granted: that enough people would find out, and know
that others had. -/

namespace Brutus.Answerable
open Phrases

variable {n : Nat} (w : World) (watch : w.Regime → _root_.Regime n)

/-- MEANING: Brutus's "answerable" is `CalledToAccount`. -/
def AnswerableMeans : Prop := ∀ r, w.Answerable r ↔ CalledToAccount (watch r)
/-- FACT: removing the great officers takes more than half the people moving together: an
election, or a legislature chosen by one. -/
def RemovalNeedsMost : Prop := ∀ r m,
  (watch r).removed m = true ∨ (watch r).keepersReplaced m = true → n < 2 * count m
/-- FACT, Brutus's: in a very large republic, fewer than half would both learn of the misconduct and
know that others had. "Acquainted with very few of their rulers"; "could not act in concert". -/
def WordDoesntSpread : Prop := ∀ r, w.Large r → 2 * count (movers (watch r)) ≤ n

/-- His premise "distance escapes control" follows from the three. -/
theorem distance_escapes_control (means : AnswerableMeans w watch) (most : RemovalNeedsMost w watch)
    (word : WordDoesntSpread w watch) : DistanceEscapesControl w := fun r large answerable =>
  have called := (means r).1 answerable
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (most r _ called) (word r large))

/-! ## The same fact, in Madison

Federalist 10 ¶20 gives two reasons a large republic keeps a bad majority from acting. The first:
"it will be more difficult for all who feel it to discover their own strength, and to act in unison
with each other." That is Brutus's fact. It says nothing about what the people want, so if it holds,
it holds for people who want to remove a bad ruler too. -/

/-- An aim people might share, and who would share it and know that others do. -/
structure Aims (n : Nat) where
  Aim : Type
  shares : Aim → Fin n → Bool
  knowsOthersShare : Aim → Fin n → Bool

/-- How many share the aim and know that others do. -/
def concerted {n : Nat} (A : Aims n) (a : A.Aim) : Nat :=
  count fun p => A.shares a p && A.knowsOthersShare a p

/-- Madison's first reason, as stated: in a large society no aim gets more than half the people
sharing it and knowing it. It covers removing a bad ruler as much as oppressing a minority, so it
leaves the officer answerable to nobody, on Brutus's terms. -/
theorem first_reason_cuts_both_ways (A : Aims n) (oppress : A.Aim) (g : _root_.Regime n)
    (removeThem : A.Aim)
    -- what moving against the ruler is: those who'd move are those sharing that aim and knowing it
    (moving_is_that_aim : ∀ p, movers g p = (A.shares removeThem p && A.knowsOthersShare removeThem p))
    (needsMost : ∀ m, g.removed m = true ∨ g.keepersReplaced m = true → n < 2 * count m)
    (madison_first : ∀ a, 2 * concerted A a ≤ n) :
    2 * concerted A oppress ≤ n ∧ ¬ CalledToAccount g := by
  refine ⟨madison_first oppress, fun called => ?_⟩
  have h := needsMost _ called
  have same : count (movers g) = concerted A removeThem := by
    unfold concerted; congr 1; funext p; exact moving_is_that_aim p
  have := madison_first removeThem
  omega

/-- Madison's second reason is one-sided: "where there is a consciousness of unjust or dishonorable
purposes, communication is always checked by distrust". A world where that holds and nothing else
does: the oppressors can't find each other and the people moving against a bad ruler can. So
Madison can keep the benefit of size without Brutus's cost, but only on his second reason. -/
theorem second_reason_is_one_sided : ∃ A : Aims 5, ∃ oppress removeThem : A.Aim,
    (∀ p, A.shares oppress p = true) ∧ 2 * concerted A oppress ≤ 5 ∧ 5 < 2 * concerted A removeThem :=
  ⟨{ Aim := Bool, shares := fun _ _ => true, knowsOthersShare := fun a _ => a },
    false, true, fun _ => rfl, by decide, by decide⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Above the control of the people"
  area := `Areas.government
  partOf := some `Brutus.record
  source := some {
    author := "Brutus"
    title := "Brutus No. 1"
    date := "18 October 1787"
    url := "https://teachingamericanhistory.org/document/brutus-i/" }
  question := "What does Brutus mean when he says officers in a large republic can't be called to account?"
  says := "Not that the people would lack the right to remove them, but that too few would learn of the misconduct and know that others had. Madison's first reason that size helps is the same fact, and it shields bad officers as much as it stops bad majorities. Only his second reason, that unjust purposes breed distrust, cuts one way."
  steps := [
    { verdict := .fails, by_ := ``Cases.paper_is_not_enough,
      says := "A fair rule for removal isn't enough: if nobody would hear of the misconduct, the ruler stays." },
    { verdict := .fails, by_ := ``Cases.knowing_alone_is_not_enough,
      says := "Nor is everyone hearing, if each hears alone and doesn't know the others did." },
    { verdict := .follows, by_ := ``distance_escapes_control,
      says := "His premise follows if removal needs most people and, in a large country, fewer than half would know and know that others did." },
    { verdict := .follows, by_ := ``first_reason_cuts_both_ways,
      says := "Madison's first reason, that people in a large society can't find each other, also stops them moving against a bad officer." },
    { verdict := .follows, by_ := ``second_reason_is_one_sided,
      says := "His second reason, distrust among people with unjust aims, is one-sided: it can stop oppressors and leave honest objectors free to find each other." }]
  opponent := "Newspapers and parties spread word across any distance. Brutus's fact was true of 1787 roads, not of the idea of a large republic."
  endings := [
    .fact "In a large country, would most people learn of an officer's misconduct and know that others had?",
    .fact "Is it harder for people with unjust aims to act together than for people objecting to a bad officer?"]
  adds := [`Phrases.CalledToAccount]

end Brutus.Answerable

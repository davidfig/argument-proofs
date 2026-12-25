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
/-- FACT, Brutus's: in a very large republic, at most half would both learn of the misconduct and
know that others had. "Acquainted with very few of their rulers"; "could not act in concert". -/
def WordDoesntSpread : Prop := ∀ r, w.Large r → 2 * count (movers (watch r)) ≤ n

/-- His premise "distance escapes control" follows from the three. -/
theorem distance_escapes_control (means : AnswerableMeans w watch) (most : RemovalNeedsMost w watch)
    (word : WordDoesntSpread w watch) : DistanceEscapesControl w := fun r large answerable =>
  have called := (means r).1 answerable
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (most r _ called) (word r large))

/-! ## The same fact, in Madison

Federalist 10 ¶20 gives two reasons a large republic keeps a bad majority from acting, both stated for
"a common motive to invade the rights of other citizens". The first: "it will be more difficult for all
who feel it to discover their own strength, and to act in unison with each other." The second: "where
there is a consciousness of unjust or dishonorable purposes, communication is always checked by distrust
in proportion to the number whose concurrence is necessary."

The first reason is put down to the size of the society, and that is Brutus's fact. Madison states it
only for unjust aims. Whether it carries over to people moving against a bad officer turns on one
reading: is what makes it hard the distance, or the aim? -/

/-- An aim people might share, whether it's unjust, and who would share it and know that others do. -/
structure Aims (n : Nat) where
  Aim : Type
  unjust : Aim → Bool
  shares : Aim → Fin n → Bool
  knowsOthersShare : Aim → Fin n → Bool

/-- How many share the aim and know that others do. -/
def concerted {n : Nat} (A : Aims n) (a : A.Aim) : Nat :=
  count fun p => A.shares a p && A.knowsOthersShare a p

/-- If the first reason is about distance, it holds for every aim, and it leaves a bad officer answerable
to nobody, on Brutus's terms. The step that does the work is the reading, not Madison's text. -/
theorem first_reason_if_about_distance (A : Aims n) (g : _root_.Regime n) (removeThem : A.Aim)
    -- what moving against the ruler is: those who'd move are those sharing that aim and knowing it
    (moving_is_that_aim : ∀ p, movers g p = (A.shares removeThem p && A.knowsOthersShare removeThem p))
    (needsMost : ∀ m, g.removed m = true ∨ g.keepersReplaced m = true → n < 2 * count m)
    -- READING: the difficulty Madison names comes from the size of the society, not from the aim
    (about_distance : ∀ a, 2 * concerted A a ≤ n) :
    ¬ CalledToAccount g := fun called => by
  have h := needsMost _ called
  have same : count (movers g) = concerted A removeThem := by
    unfold concerted; congr 1; funext p; exact moving_is_that_aim p
  have := about_distance removeThem
  omega

/-- If both reasons are about unjust aims only, they leave room for honest objectors. Here the first
reason holds for the unjust aim, distrust keeps everyone who shares it from knowing the others do, and
the people moving against a bad officer find each other. So Madison can keep the benefit of size
without Brutus's cost, but only by reading his reasons as being about the aim. -/
theorem both_reasons_if_about_the_aim : ∃ A : Aims 5, ∃ oppress removeThem : A.Aim,
    A.unjust oppress = true ∧ A.unjust removeThem = false ∧
    (∀ p, A.shares oppress p = true) ∧
    -- distrust: nobody sharing the unjust aim knows that the others do
    (∀ p, A.knowsOthersShare oppress p = false) ∧
    -- so the first reason holds for it: no majority acts on it
    2 * concerted A oppress ≤ 5 ∧
    -- and the honest aim still reaches a majority
    5 < 2 * concerted A removeThem :=
  ⟨{ Aim := Bool, unjust := fun a => !a, shares := fun _ _ => true, knowsOthersShare := fun a _ => a },
    false, true, rfl, rfl, fun _ => rfl, fun _ => rfl, by decide, by decide⟩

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
  says := "Not that the people would lack the right to remove them, but that too few would learn of the misconduct and know that others had. Madison's first reason that size helps rests on the same fact. If what makes it hard is distance, it shields bad officers as much as it stops bad majorities. Madison can escape only by reading both his reasons as being about unjust aims."
  steps := [
    { verdict := .fails, by_ := ``Cases.paper_is_not_enough,
      says := "A fair rule for removal isn't enough: if nobody would hear of the misconduct, the ruler stays." },
    { verdict := .fails, by_ := ``Cases.knowing_alone_is_not_enough,
      says := "Nor is everyone hearing, if each hears alone and doesn't know the others did." },
    { verdict := .follows, by_ := ``distance_escapes_control,
      says := "His premise follows if removal needs most people and, in a large country, fewer than half would know and know that others did." },
    { verdict := .follows, by_ := ``first_reason_if_about_distance,
      says := "If Madison's first reason is about distance, it also stops people moving against a bad officer. He states it only for unjust aims; carrying it over is a reading." },
    { verdict := .follows, by_ := ``both_reasons_if_about_the_aim,
      says := "If both his reasons are about unjust aims, distrust can stop oppressors and leave honest objectors free to find each other." }]
  opponent := "Newspapers and parties spread word across any distance. Brutus's fact was true of 1787 roads, not of the idea of a large republic."
  endings := [
    .fact "In a large country, would most people learn of an officer's misconduct and know that others had?",
    .fact "Is it harder for people with unjust aims to act together than for people objecting to a bad officer?",
    .meaning "Is Madison's first reason about distance, or about unjust aims?"]
  adds := [`Phrases.CalledToAccount]

end Brutus.Answerable

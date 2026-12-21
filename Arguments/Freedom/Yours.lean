import Arguments.Core.Tools
import Arguments.Core.Record

/-! What makes something yours?

`Free.lean` ends on this: every surviving definition of "free" leans on a line between what's
mine and what isn't, and the line can't be read off who has power. So where does it come from?

Each section is one attempt. Each fails in a way that suggests the next. -/

namespace Ideas.Yours

/-! ## Attempt 1: it's mine if it affects only me -/

/-- An act is `p`'s business if it touches nobody else. -/
def AffectsOnly {P A : Type} (touches : A → P → Prop) (p : P) (a : A) : Prop :=
  ∀ q, touches a q → q = p

/-- If being bothered counts as being touched, and someone is always bothered, then nothing is
anyone's. The definition hands the line to whoever minds the most. -/
theorem busybodies_own_everything {P A : Type} (touches : A → P → Prop)
    (someone_minds : ∀ a p, ∃ q, q ≠ p ∧ touches a q) : ∀ p a, ¬ AffectsOnly touches p a :=
  fun p a only => let ⟨q, other, minds⟩ := someone_minds a p; other (only q minds)

/-! So minding can't count as being touched. Then what does? "It interferes with something of
yours" is the natural answer, and it's circular: it needs the line to draw the line. A circular
definition can still be useful if only one line fits it. So: how many fit? -/

/-! ## Attempt 2: any line that treats everyone alike

Two people. Each could do something that lands on the other: smoke next to them, or hit them. A
line says who decides whether it happens. People are `false` and `true`, so `!p` is the other. -/

/-- For each doer, who decides whether they may do it. -/
abbrev Line := Bool → Bool

/-- The doer decides: everyone may smoke, or hit. -/
def doerDecides : Line := fun doer => doer
/-- The one it lands on decides: everyone may refuse it. -/
def receiverDecides : Line := fun doer => !doer
/-- One person decides everything. -/
def masterDecides : Line := fun _ => true

/-- Swapping the two people changes nothing. -/
def TreatsAlike (l : Line) : Prop := ∀ doer, l (!doer) = !(l doer)

/-- Treating people alike rules out masters… -/
theorem no_masters : ¬ TreatsAlike masterDecides := fun h => absurd (h true) (by decide)

/-- …and leaves exactly two lines. -/
theorem two_lines_left (l : Line) : TreatsAlike l ↔ l = doerDecides ∨ l = receiverDecides := by
  constructor
  · intro h
    have h1 := h true
    cases e : l true
    · right; funext d; cases d <;> simp_all [receiverDecides]
    · left; funext d; cases d <;> simp_all [doerDecides]
  · rintro (rfl | rfl) d <;> cases d <;> rfl

/-! "Everyone may hit anyone" treats people exactly as alike as "nobody may be hit without
agreeing". Fairness kills masters and can't tell a right to swing from a right not to be hit. -/

/-! ## Attempt 3: the fair line everyone would pick

What differs is the stakes. `gain p` is what doing it is worth to `p`, and `loss p` is what having
it done to them costs. If everyone may, everyone does, and each gets `gain - loss`. If everyone may
refuse, everyone does, and each gets 0. (Bargaining between them is left out.) -/

def ifAllowed (gain loss : Bool → Int) (p : Bool) : Int := gain p - loss p

/-- When everyone's stakes are the same, everyone picks the same line, and which one is a fact:
does it hurt more to receive than it's worth to do? Hitting: yes. Humming: probably not. -/
theorem same_stakes_same_line (g c : Int) (p : Bool) :
    (ifAllowed (fun _ => g) (fun _ => c) p < 0 ↔ g < c) := by
  show g - c < 0 ↔ g < c; omega

/-- When stakes differ, one person can want each line. -/
theorem different_stakes_no_agreement : ∃ gain loss : Bool → Int,
    0 < ifAllowed gain loss true ∧ ifAllowed gain loss false < 0 :=
  ⟨fun p => if p then 5 else 1, fun p => if p then 1 else 5, by decide⟩

/-! ## Attempt 4: the line you'd pick not knowing which person you'll be -/

/-- Judge by the total: a gain to one can outweigh a loss to the other. -/
def goodInTotal (gain loss : Bool → Int) : Prop :=
  0 < ifAllowed gain loss true + ifAllowed gain loss false
/-- Judge by whoever comes off worse. -/
def goodForTheWorstOff (gain loss : Bool → Int) : Prop :=
  0 < ifAllowed gain loss true ∧ 0 < ifAllowed gain loss false

/-- Same people, same stakes, same ignorance of who you'll be, and the two ways of judging draw
opposite lines. Every fact is settled here. What's left is how to weigh one person's gain against
another's loss. FLOOR. -/
theorem floor_how_to_weigh_people : ∃ gain loss : Bool → Int,
    goodInTotal gain loss ∧ ¬ goodForTheWorstOff gain loss :=
  ⟨fun p => if p then 10 else 1, fun p => if p then 1 else 3, by
    constructor
    · unfold goodInTotal; decide
    · unfold goodForTheWorstOff; decide⟩

/-! ## A side tunnel: even a settled line causes trouble

Suppose the line is agreed. One book, and three outcomes: the prude reads it, the lewd reads it, or
nobody does. (Sen's "liberal paradox", 1970.) -/

inductive Outcome where
  | prudeReads | lewdReads | nobody
  deriving DecidableEq

open Outcome

/-- The prude: best if nobody reads it, and rather me than him. Higher is better. -/
def prude : Outcome → Nat | nobody => 2 | prudeReads => 1 | lewdReads => 0
/-- The lewd: rather the prude than me, and anyone rather than nobody. -/
def lewd : Outcome → Nat | prudeReads => 2 | lewdReads => 1 | nobody => 0

/-- `a` rules out `b`: it's one person's own business and they prefer `a`, or both prefer `a`. -/
def RulesOut (a b : Outcome) : Prop :=
  -- whether the prude reads is the prude's business
  (((a = nobody ∧ b = prudeReads) ∨ (a = prudeReads ∧ b = nobody)) ∧ prude b < prude a) ∨
  -- whether the lewd reads is the lewd's business
  (((a = nobody ∧ b = lewdReads) ∨ (a = lewdReads ∧ b = nobody)) ∧ lewd b < lewd a) ∨
  -- both want it
  (prude b < prude a ∧ lewd b < lewd a)

/-- Let each decide their own reading, and follow what everyone agrees on, and *every* outcome is
ruled out. -/
theorem own_business_against_unanimity : ∀ b, ∃ a, RulesOut a b
  | prudeReads => ⟨nobody, by unfold RulesOut; decide⟩
  | lewdReads => ⟨prudeReads, by unfold RulesOut; decide⟩
  | nobody => ⟨lewdReads, by unfold RulesOut; decide⟩

/-- The trouble comes from caring about each other's reading. If each person's contentment depends
only on their own business, letting each decide leaves nobody anything to gain. It's the busybody
from Attempt 1 again: two different failures with one root. -/
theorem no_trouble_without_busybodies {P : Type} (want : P → Bool)
    (content : P → Bool → Nat) (own : ∀ p b, content p b ≤ content p (want p))
    (other : P → Bool) : ∀ p, content p (other p) ≤ content p (want p) :=
  fun p => own p (other p)

/-! ## The record -/

@[argument] def record : Argument where
  title := "What makes something yours?"
  area := `Areas.power
  partOf := some `Ideas.Free.record
  question := "Freedom needs a line between what's yours and what isn't. Where does it come from?"
  says := "Four ways to draw it, each failing in a way that suggests the next, down to how to weigh one person's gain against another's loss."
  steps := [
    { verdict := .fails, by_ := ``busybodies_own_everything,
      says := "\"It's mine if it affects only me\" gives everything to whoever minds the most." },
    { verdict := .follows, by_ := ``no_masters,
      says := "Treating people alike rules out masters." },
    { verdict := .fails, by_ := ``two_lines_left,
      says := "But it leaves two opposite lines: everyone may hit, and everyone may refuse to be hit." },
    { verdict := .fails, by_ := ``different_stakes_no_agreement,
      says := "Asking which line everyone would pick fails when their stakes differ." },
    { verdict := .undecided, by_ := ``floor_how_to_weigh_people,
      says := "Not knowing who you'll be doesn't settle it: judging by the total and judging by the worst off draw opposite lines." },
    { verdict := .follows, by_ := ``own_business_against_unanimity,
      says := "Even an agreed line causes trouble when people care about each other's business (Sen)." }]
  opponent := "The line comes from history: you made it, were given it, or agreed to it. None of these attempts looks at that."
  endings := [
    .value "How do you weigh one person's gain against another's loss?",
    .model "Bargaining between the two people is left out."]
  stage := .dug

end Ideas.Yours

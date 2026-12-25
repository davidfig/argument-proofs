import Arguments.Core.Tools

/-! The shared phrases: ideas that more than one argument can use.

Rules:
* **A phrase, not a word.** If something can mean two things, it isn't here yet; its meanings are.
  Everyday words like "free" survive only as signposts, in `@[phrase "free"]`, so `#phrases` can
  lead from the word to the ideas behind it.
* **Start narrow.** Widen a phrase only when a second argument needs it and every proof still holds.
* **A phrase can be challenged** by challenging the words inside it. Changing one here re-checks
  every argument that uses it. -/

namespace Phrases

/-! ## People, what they want, and who decides -/

/-- What each person wants on each issue: yes or no. -/
abbrev Wants (n : Nat) (I : Type) := Fin n → I → Bool

/-- Whose business an issue is, from one person's point of view. -/
inductive Whose where
  | mine | shared | theirs
  deriving DecidableEq

/-- One person's situation. The `rule` is the whole of who has power over what: it says what
happens for *every* way people might want things, not only for what they want today. -/
structure Situation (n : Nat) (I : Type) where
  rule : Wants n I → I → Bool
  /-- What people in fact want. -/
  actual : Wants n I
  me : Fin n
  /-- The line: which issues are mine, which are shared, which are someone else's. -/
  line : I → Whose

/-- How many people a test picks out. -/
def count {n : Nat} (f : Fin n → Bool) : Nat := (List.finRange n).countP f

/-- How many say yes to an issue. -/
def ayes {n : Nat} {I : Type} (w : Wants n I) (i : I) : Nat := count fun p => w p i

/-- More than half say yes. -/
def majority {n : Nat} {I : Type} (w : Wants n I) (i : I) : Bool := decide (n < 2 * ayes w i)

/-- How many want the opposite of what I want on an issue. -/
def against {n : Nat} {I : Type} (w : Wants n I) (me : Fin n) (i : I) : Nat :=
  count fun p => w p i != w me i

/-! ## Phrases people mean by "free" -/

section Definitions
variable {n : Nat} {I : Type} (s : Situation n I)

/-- Everything goes the way they want. (The strictest reading of assenting to the laws: Brutus I.) -/
@[phrase "free"]
def GetsTheirWay : Prop := ∀ i, s.rule s.actual i = s.actual s.me i

/-- They get their way in their own affairs: in my own business, what I want is what happens. -/
@[phrase "free"]
def GetsTheirWayInTheirOwnAffairs : Prop :=
  ∀ i, s.line i = .mine → s.rule s.actual i = s.actual s.me i

/-- They have an equal say in shared affairs: on shared issues only the number of votes counts, not whose they are,
more votes for something never hurt it, and my vote can make a difference. -/
@[phrase "free"]
def HasAnEqualSayInSharedAffairs : Prop := ∀ i, s.line i = .shared →
  (∀ w w', ayes w i ≤ ayes w' i → s.rule w i = true → s.rule w' i = true) ∧
  ∃ w w', (∀ q, q ≠ s.me → w q = w' q) ∧ s.rule w i ≠ s.rule w' i

/-- They get their way in their own affairs, whatever anyone else wants: in my own business what I want happens, *whatever* anyone wants. Nobody has
the power to interfere, whether or not they'd use it. This is about the rule as it stands. It doesn't
ask who could change the rule: `Freedom/Keeping.lean` does, and then nobody passes. -/
@[phrase "free"]
def NobodyCouldInterfere : Prop := ∀ w i, s.line i = .mine → s.rule w i = w s.me i

/-- They get their way in their own affairs, unless at least `t` people turn on them: I'm left alone, and nobody could change that without at least `t` people
turning against me. Security in degrees. -/
@[phrase "free"]
def LeftAloneUnlessAtLeast (t : Nat) : Prop := GetsTheirWayInTheirOwnAffairs s ∧
  ∀ w i, s.line i = .mine → s.rule w i ≠ w s.me i → t ≤ against w s.me i

/-- Shared affairs go as most people want, whatever they want: Brutus No. 1's "the people give their assent
to the laws", in person or through representatives who know their minds and voice them. -/
@[phrase "free"]
def SharedAffairsGoAsMostWant : Prop := ∀ w i, s.line i = .shared → s.rule w i = majority w i

/-- Nobody could interfere in their own affairs, and they have an equal say in shared ones. -/
@[phrase "free"]
def NobodyCouldInterfereAndEqualSay : Prop :=
  NobodyCouldInterfere s ∧ HasAnEqualSayInSharedAffairs s

/-- They're left alone unless many turn on them, and they have an equal say in shared affairs. -/
@[phrase "free"]
def LeftAloneUnlessManyAndEqualSay (t : Nat) : Prop :=
  LeftAloneUnlessAtLeast s t ∧ HasAnEqualSayInSharedAffairs s

end Definitions

/-- Where my want comes from: `now` is what someone else is currently willing, and `past` is how I
was raised and what happened to me. -/
structure Mind where
  want : (now past : Bool) → Bool


/-- Nobody can steer what they want: what someone else wills now makes no difference to it. -/
@[phrase "free"]
def NobodyCanSteer (m : Mind) : Prop := ∀ now now' past, m.want now past = m.want now' past

/-- Someone's situation, and where their wants come from. -/
structure Life (n : Nat) (I : Type) where
  situation : Situation n I
  mind : Mind

/-! ## Power over others -/

/-- Groups, and what each could do to the others. -/
structure Society where
  Group : Type
  /-- The group could gain at others' expense. -/
  couldGain : Group → Prop
  hasPower : Group → Prop
  /-- `checks h g`: group `h` is able to stop group `g`. `checks g g` would be conscience. -/
  checks : Group → Group → Prop
  large : Prop

/-- Someone could harm the others and nobody could stop them: some group could gain from it, could do it, and nobody can stop it. -/
@[phrase "tyranny"]
def SomeoneCouldHarmUnstopped (s : Society) := ∃ g, s.couldGain g ∧ s.hasPower g ∧ ∀ h, ¬ s.checks h g

/-- This one person can stop me in my own affairs, even with everyone else on my side. -/
def CanOverrideAlone {n : Nat} {I : Type} (s : Situation n I) (p : Fin n) : Prop :=
  p ≠ s.me ∧ ∃ w i, s.line i = .mine ∧ (∀ q, q ≠ p → w q i = w s.me i) ∧ s.rule w i ≠ w s.me i

/-- A situation seen as a society, so that arguments about governments apply to one person's life.
Everyone counts as able to gain. Nobody is listed as a check, because `CanOverrideAlone` already
asks what happens when everyone else tries to stop it. -/
def societyOf {n : Nat} {I : Type} (s : Situation n I) : Society where
  Group := Fin n
  couldGain _ := True
  hasPower := CanOverrideAlone s
  checks _ _ := False
  large := False

end Phrases

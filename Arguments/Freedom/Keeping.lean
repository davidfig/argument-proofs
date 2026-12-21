import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Freedom.Free

/-! Who keeps the rule?

In `Free.lean` the rule just happens: "nobody could interfere" is true because the model says so.
In the world, a rule holds because people hold it. This file puts them in, and it changes two of
the earlier answers. -/

namespace Ideas.Keeping
open Phrases Cases Ideas.Free

/-! ## The model: a rule holds unless the people breaking it are stronger -/

/-- The strength of the people a test picks out. -/
def strength {n : Nat} (pow : Fin n → Nat) (f : Fin n → Bool) : Nat :=
  ((List.finRange n).map fun p => if f p then pow p else 0).sum

/-- Everyone's strength together. -/
def total {n : Nat} (pow : Fin n → Nat) : Nat := strength pow fun _ => true

/-- My right to decide my own life, kept by people. `w p` is what person `p` wants done with my
life. I get my way unless those against me have more than half the strength. -/
def kept {n : Nat} (pow : Fin n → Nat) (me : Fin n) (w : Fin n → Bool) : Bool :=
  if total pow < 2 * strength pow (fun p => w p != w me) then !(w me) else w me

theorem strength_split {n : Nat} (pow : Fin n → Nat) (f : Fin n → Bool) :
    strength pow f + strength pow (fun p => !f p) = total pow := by
  unfold total strength
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases c : f a = true <;> simp [c] at ih ⊢ <;> omega

theorem strength_one {n : Nat} (pow : Fin n → Nat) (me : Fin n) :
    strength pow (fun p => p == me) = pow me := by
  have gen : ∀ l : List (Fin n), l.Nodup →
      (l.map fun p => if (p == me) = true then pow p else 0).sum = if me ∈ l then pow me else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro nd
      have ⟨notin, nd'⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, List.sum_cons, ih nd']
      by_cases c : a = me
      · subst c; simp [notin]
      · have : ¬ me = a := fun e => c e.symm
        simp [c, this]
  have := gen _ (List.nodup_finRange n)
  simpa [strength, List.mem_finRange] using this

/-! ## Result 1: nobody is secure -/

/-- Unless I'm at least as strong as everyone else together, there's something people could want
that takes my life out of my hands. So "secure" (nobody *could* interfere) describes no one in a
world where people keep the rules. It survived the clear cases only because the model kept the
rule for free. -/
theorem nobody_is_secure {n : Nat} (pow : Fin n → Nat) (me : Fin n)
    (not_a_giant : 2 * pow me < total pow) : ∃ w, kept pow me w ≠ w me := by
  refine ⟨fun p => !(p == me), ?_⟩
  have s := strength_split pow (fun p => p == me)
  rw [strength_one] at s
  have e : (fun p => (!(p == me)) != (!(me == me))) = fun p => !(p == me) := by
    funext p; simp
  unfold kept
  simp only [e]
  rw [ite_eq_left (by omega)]
  simp

/-- A right on paper, kept by equally strong people, *is* majority rule. The society with a perfect
constitution and the tolerant majority from `Free.lean` are the same society. -/
theorem paper_right_is_majority_rule {k : Nat} (me : Fin (2*k+1)) (w : Fin (2*k+1) → Bool) :
    kept (fun _ => 1) me w = decide (2*k+1 < 2 * count w) := by
  have str : ∀ f : Fin (2*k+1) → Bool, strength (fun _ => 1) f = count f := by
    intro f; unfold strength count
    induction List.finRange (2*k+1) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; omega
  have all : total (fun _ : Fin (2*k+1) => 1) = 2*k+1 := by
    unfold total; rw [str]; simp [count]
  have split := count_not w
  unfold kept
  rw [all, str]
  cases hm : w me with
  | true =>
    have e : (fun p => w p != true) = fun p => !w p := by funext p; cases w p <;> rfl
    rw [e]; split <;> rename_i c <;> symm <;> simp <;> omega
  | false =>
    have e : (fun p => w p != false) = w := by funext p; cases w p <;> rfl
    rw [e]; split <;> rename_i c <;> symm <;> simp <;> omega

/-! ## Result 2: it was never size, it was spread -/

/-- If one person is stronger than everyone else together, that one person is enough, however many
people there are. `Free.lean` said more people make you more guarded. That was only true because
everyone there was equally strong. -/
theorem size_without_spread {n : Nat} (pow : Fin n → Nat) (me giant : Fin n) (h : giant ≠ me)
    (strong : total pow < 2 * pow giant) :
    ∃ w, kept pow me w ≠ w me ∧ count (fun p => w p != w me) = 1 := by
  have e : (fun p => (p == giant) != (me == giant)) = fun p => p == giant := by
    funext p
    have m : (me == giant) = false := beq_false_of_ne h.symm
    rw [m]; cases (p == giant) <;> rfl
  refine ⟨fun p => p == giant, ?_, by
    show count (fun p => (p == giant) != (me == giant)) = 1
    rw [e]; exact count_one giant⟩
  show (if total pow < 2 * strength pow (fun p => (p == giant) != (me == giant))
    then !(me == giant) else (me == giant)) ≠ (me == giant)
  rw [e, strength_one, ite_eq_left strong]; simp

/-! The same theorem covers people who move together. Read each "person" as a group that acts as
one, and its strength as its size. A million people in one bloc are one will. So what guards you is
how many *independent* wills it would take, not how many heads. -/

/-! ## Under that: why do people keep a rule at all?

Say each person stands up for the rule if they expect at least `t` others to. -/

/-- Everyone is doing what they'd do, given what the others are doing. -/
def Steady {n : Nat} (t : Nat) (stands : Fin n → Bool) : Prop :=
  ∀ p, stands p = decide (t ≤ count fun q => stands q && !(q == p))

/-- The same people, strengths and laws support both a kept rule and an abandoned one. What
decides is what each expects of the others. So whether my freedom holds isn't a fact about the law
or about power. It's a fact about what people expect. -/
theorem kept_or_abandoned {n t : Nat} (some_needed : 1 ≤ t) (enough : t + 1 ≤ n) :
    Steady (n := n) t (fun _ => true) ∧ Steady (n := n) t (fun _ => false) := by
  constructor
  · intro p
    have h : count (fun q => true && !(q == p)) + 1 = count (fun _ : Fin n => true) :=
      count_without (fun _ => true) p rfl
    have a : count (fun _ : Fin n => true) = n := by simp [count]
    symm; apply decide_eq_true
    show t ≤ count (fun q => true && !(q == p)); omega
  · intro p
    have a : count (fun q : Fin n => false && !(q == p)) = 0 := by simp [count]
    symm; apply decide_eq_false; rw [a]; omega

/-! ## The record -/

@[argument] def record : Argument where
  title := "Who keeps the rule?"
  area := `Areas.power
  partOf := some `Ideas.Free.record
  question := "If a right holds only because people hold it, who is secure?"
  says := "Nobody is fully secure, a right on paper is majority rule, and what guards you is power being spread out, not there being many people."
  steps := [
    { verdict := .follows, by_ := ``nobody_is_secure,
      says := "Unless you're stronger than everyone else together, there's something people could want that takes your life out of your hands." },
    { verdict := .follows, by_ := ``paper_right_is_majority_rule,
      says := "A right kept by equally strong people is majority rule." },
    { verdict := .breaks, by_ := ``size_without_spread,
      says := "One person stronger than everyone else is enough to override you, however many people there are. So it was never size that guarded you." },
    { verdict := .follows, by_ := ``kept_or_abandoned,
      says := "The same people and laws support a kept rule and an abandoned one. What decides is what each expects of the others." }]
  opponent := "Strength isn't only votes and force. A written right changes what people expect, and expectation is what this ends on."
  endings := [
    .fact "What makes people expect each other to stand up for a rule?"]
  stage := .dug

end Ideas.Keeping

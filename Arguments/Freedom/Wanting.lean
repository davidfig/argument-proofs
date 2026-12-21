import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Cases

/-! What is it to want something?

Everything so far takes people's wants as given. But a want can be put there. Someone made to want
what their master wants gets everything they want, by every definition in `Free.lean`. -/

namespace Ideas.Wanting
open Phrases Cases

/-! ## Attempt 1: a want is mine if nothing outside me shaped it -/

def Unshaped (m : Mind) : Prop := ∀ a b c d, m.want a b = m.want c d

/-- Too strong: it says anyone who was ever brought up isn't free. -/
theorem unshaped_rules_out_everyone : ¬ Unshaped raised := fun h =>
  absurd (h true true true false) (by decide)

/-- Worse, all it leaves is a want that would be the same whatever happened. That's not
independence, it's being stuck. -/
theorem unshaped_is_stuck (m : Mind) (h : Unshaped m) : ∃ b, ∀ now past, m.want now past = b :=
  ⟨m.want true true, fun a b => h a b true true⟩

/-! ## Attempt 2: a want is mine if I endorse it

And if I want to want it, and want to want to want it… (Frankfurt's higher-order desires.) -/

/-- A mind with a want at every level: level 0 is the want, level 1 is wanting to have it, and so
on. -/
abbrev Tower := Nat → (now : Bool) → Bool

/-- At this moment, each of the first `d` levels backs the one below. -/
def Endorsed (t : Tower) (now : Bool) (d : Nat) : Prop := ∀ k, k < d → t (k+1) now = t k now

/-- Someone else sets every level. -/
def deepPuppet : Tower := fun _ now => now

/-- However many levels you check, the deep puppet passes. Adding levels can't help, because
whatever could tamper with a want can tamper with the wanting to want. -/
theorem endorsement_never_catches_it :
    ∀ d now, Endorsed deepPuppet now d ∧ deepPuppet 0 true ≠ deepPuppet 0 false :=
  fun _ _ => ⟨fun _ _ => rfl, by decide⟩

/-! ## Attempt 3: a want is mine if nobody can steer it

This is the lesson from the kind master, used again one step further in: look at what others
*could* do to it, not at what the want is or how it feels. -/

-- `Phrases.NobodyCanSteer`, in `Areas/Power/Phrases.lean`.

theorem puppet_is_steered : ¬ NobodyCanSteer puppet := fun h => absurd (h true false true) (by decide)
theorem raised_is_unsteered : NobodyCanSteer raised := fun _ _ _ => rfl

/-! ## The case that splits what's left

A programmer set my wants on purpose, then died. Nobody can steer me now. -/

/-- What the past was: just life, or someone's design. -/
inductive Past where
  | life | design
  deriving DecidableEq

/-- The same mind, with two different histories. -/
def grewUp : Mind × Past := (raised, .life)
def programmed : Mind × Past := (raised, .design)

/-- No test of the mind itself, or of who can reach it now, can tell these two apart. If you think
the programmed person is less free, you think *history* matters: how a want came about, not only
what it is or who controls it. FLOOR. -/
theorem floor_history (d : Mind → Prop) : d grewUp.1 ↔ d programmed.1 := Iff.rfl

/-! ## The record -/

@[argument] def record : Argument where
  title := "What is it to want something?"
  area := `Areas.power
  partOf := some `Ideas.Free.record
  question := "If someone else put the want there, is it yours?"
  says := "Endorsing a want never shows it's yours, however many times you do it. Asking who could steer it does."
  steps := [
    { verdict := .fails, by_ := ``unshaped_rules_out_everyone,
      says := "\"Nothing outside shaped it\" says nobody who was brought up is free." },
    { verdict := .fails, by_ := ``endorsement_never_catches_it,
      says := "\"I endorse it\" passes a puppet whose endorsements are set too, at any number of levels." },
    { verdict := .follows, by_ := ``puppet_is_steered,
      says := "\"Nobody can steer it\" catches the puppet." },
    { verdict := .undecided, by_ := ``floor_history,
      says := "But nothing about a mind now can tell someone who grew up from someone who was designed." }]
  opponent := "Everyone can be steered a little: by adverts, friends and hunger. A test that asks who could steer you may leave nobody free."
  endings := [
    .value "Does how a want came about matter, once nobody can reach it any more?"]
  adds := [`Phrases.NobodyCanSteer]
  stage := .dug

end Ideas.Wanting

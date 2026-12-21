import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Freedom.Free
import Arguments.Freedom.Yours

/-! Two last tunnels, dug to see if they lead anywhere new. Both come back out at the line. -/

namespace Ideas.Edges
open Phrases Cases Ideas.Free Ideas.Yours

/-! ## Tunnel 1: nobody stops me, but I can't

A rock blocks my path. A shopkeeper won't give me bread I can't pay for. Is either a loss of
freedom? -/

/-- Whether I get what I want, given what I want and what the other person is willing. -/
abbrev Barrier := (mine other : Bool) → Bool

/-- A rock: I don't get through, whatever anyone wants. -/
def rock : Barrier := fun _ _ => false
/-- Bread on someone else's shelf: I get it if I want it and they agree. -/
def bread : Barrier := fun mine other => mine && other

/-- Someone else's will makes a difference to whether I get it. -/
def UpToSomeone (b : Barrier) : Prop := ∃ mine, b mine true ≠ b mine false

/-- The test that sorted the kind master ("what could others do?") sorts these too. The rock isn't
anyone's power over me. The shelf is: being too poor for bread means being stopped by people. -/
theorem poverty_is_not_a_rock : ¬ UpToSomeone rock ∧ UpToSomeone bread :=
  ⟨fun ⟨_, h⟩ => h rfl, true, by decide⟩

/-- Two people and one loaf: person 0 holds it, I'm person 1. -/
def shelf (whose : Whose) : Situation 2 Unit :=
  ⟨fun w i => w 1 i && w 0 i, fun _ _ => true, 1, fun _ => whose⟩

/-- But whether that's a loss of *my* freedom or a use of *theirs* depends on whose the bread is.
Same rule, same people. LOOP: back to the line. -/
theorem poverty_is_about_the_line : ¬ NobodyCouldInterfere (shelf .mine) ∧ NobodyCouldInterfere (shelf .theirs) :=
  ⟨fun h => absurd (h (fun p _ => decide (p = 1)) () rfl) (by decide), fun _ _ h => nomatch h⟩

/-! ## Tunnel 2: binding myself

Ulysses has himself tied to the mast. The man who gave the order and the man who begs to be let go
want different things, so treat them as two people: `false` is earlier, `true` is later. A line
says which of them decides what each one does. -/

/-- Nobody can decide what's already been done. -/
def RespectsTime (l : Line) : Prop := l false = false

/-- "The earlier self decides for both" is what every promise, contract and constitution needs.
Between two people, it would be a master. -/
def earlierDecides : Line := fun _ => false

theorem a_promise_is_a_master : RespectsTime earlierDecides ∧ ¬ TreatsAlike earlierDecides :=
  ⟨rfl, fun h => absurd (h true) (by decide)⟩

/-- The only line that treats both selves alike and respects time lets each decide for itself. So
fairness between moments leaves no room for binding promises. -/
theorem fair_to_every_moment_means_no_promises (l : Line) (fair : TreatsAlike l)
    (time : RespectsTime l) : l = doerDecides := by
  rcases (two_lines_left l).mp fair with h | h
  · exact h
  · subst h; exact absurd (show (true : Bool) = false from time) (by decide)

/-! Read "earlier" and "later" as generations and this is a constitution that's hard to amend: the
founders rule people who never agreed. That's where Madison came in. LOOP: back to the line again,
but where treating people alike can't help draw it, because time only runs one way. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Two edges: poverty and promises"
  area := `Areas.power
  partOf := some `Ideas.Yours.record
  question := "Does being unable to afford something make you unfree? Does binding your future self?"
  says := "Both lead back to the line. Being too poor for bread means being stopped by people, but whose freedom is at stake depends on whose bread it is. And treating your earlier and later selves alike leaves no room for promises."
  steps := [
    { verdict := .follows, by_ := ``poverty_is_not_a_rock,
      says := "A rock in your path isn't anyone's power over you. Bread on someone's shelf is." },
    { verdict := .undecided, by_ := ``poverty_is_about_the_line,
      says := "Whether that's your freedom or theirs depends on whose bread it is." },
    { verdict := .follows, by_ := ``a_promise_is_a_master,
      says := "The earlier self deciding for both would be a master, if they were two people." },
    { verdict := .follows, by_ := ``fair_to_every_moment_means_no_promises,
      says := "Treating every moment alike leaves no binding promises." }]
  opponent := "Your earlier and later selves aren't two people, so nobody is being ruled."
  endings := [
    .meaning "Whose is the bread? The same line as before.",
    .meaning "Is your later self someone else?"]

end Ideas.Edges

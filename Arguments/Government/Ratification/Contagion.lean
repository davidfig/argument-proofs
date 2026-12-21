import Arguments.Core.Tools
import Arguments.Core.Record

/-! The contagion argument, computed.

Madison, Federalist 10 ¶22: "A rage for paper money, for an abolition of debts, for an equal
division of property, or for any other improper or wicked project, will be less apt to pervade the
whole body of the Union than a particular member of it." Hume says the same in "Idea of a Perfect
Commonwealth" ("the parts are so distant and remote"), and Montesquieu in Spirit of the Laws IX.1
("Should abuses creep into one part, they are reformed by those that remain sound").

The hidden premises, made explicit: a passion takes the national government only if a majority of
the 13 states catch it, and each state catches it **independently** with the same chance. Below,
the chance is a fraction `a / (a + c)`, and every probability is an exact count of weighted
outcomes out of `(a + c) ^ 13`, so Lean checks it by computation. -/

namespace Contagion

/-- Pascal's triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Out of `(a + c) ^ n` equally weighted outcomes, how many have a majority of the `n` states
catching the passion, when each catches it with chance `a / (a + c)`, independently. -/
def waysMostCatchIt (n a c : Nat) : Nat :=
  ((List.range (n + 1)).filter fun k => decide (n < 2 * k)).foldl
    (fun s k => s + binom n k * a ^ k * c ^ (n - k)) 0

/-- A rare passion (each state one chance in four): one state falls 25% of the time, the Union
under 3%. Madison is right. -/
theorem rare_passion_stopped : 100 * waysMostCatchIt 13 1 3 < 3 * 4 ^ 13 := by decide

/-- A common passion (each state six chances in ten): the Union falls **more** often than any one
state, over 70% against 60%. Extending the sphere amplifies whatever most places lean toward. -/
theorem common_passion_amplified : 10 * waysMostCatchIt 13 6 4 > 7 * 10 ^ 13 := by decide

/-- If the states move together (a national mood), the Union falls exactly when one state does:
size gives no protection. With half the passions national and half local (independent), a rare
passion takes the Union about 14% of the time, not under 3%. -/
theorem half_national_mood :
    -- half the time: one draw for everyone (chance 1/4); half the time: independent draws
    100 * (4 ^ 12 * 1 + waysMostCatchIt 13 1 3) > 13 * (2 * 4 ^ 13) := by decide

/-! So the argument rests on two atoms Madison doesn't state:
- **independence**: states catch passions separately, not from a shared national cause;
- **rarity**: the wicked project is something each state is less likely than not to catch.

Brutus's premise that a large country is diverse supports independence. His other worry, that a
consolidated government and a national press would make the country one, attacks it. This is the
same problem as AI monitors that fail together: several checks are worth more than one only if
their failures are independent. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"A rage for paper money\" won't spread"
  area := `Areas.government
  partOf := some `Bedrock.record
  source := some {
    author := "James Madison"
    title := "Federalist No. 10"
    date := "22 November 1787"
    url := "https://avalon.law.yale.edu/18th_century/fed10.asp" }
  question := "Does a larger union stop a bad idea from taking over?"
  says := "Yes, if each state catches it separately and most lean against it. If most lean toward it, a larger union makes it more certain."
  steps := [
    { verdict := .follows, by_ := ``rare_passion_stopped,
      says := "If each state has one chance in four, the union falls less than 3% of the time." },
    { verdict := .fails, by_ := ``common_passion_amplified,
      says := "If each has six in ten, the union falls more often than any one state." },
    { verdict := .fails, by_ := ``half_national_mood,
      says := "If half of passions are national, a rare one takes the union about 14% of the time." }]
  opponent := "A national press and national parties make the states move together."
  endings := [
    .fact "Do states catch passions separately?",
    .fact "Are most states against the project to begin with?"]

end Contagion

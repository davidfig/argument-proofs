import Arguments.Core.Tools
import Arguments.Core.Record

/-! Who will the people obey? Brutus IV against Federalist 46 and Federalist 27.

Brutus IV ¶5–7 argues that a free government's laws rest on the people's confidence. The people won't
know the distant federal representatives, so federal laws "must be executed by force, or not
executed at all".

Federalist 46 ¶2 grants the premise: "the first and most natural attachment of the people will be
to the governments of their respective States". Then ¶9 does the arithmetic. An army of 25–30
thousand faces a militia of nearly half a million, officered by the states.

Federalist 27 (Hamilton) says the opposite about the future. Confidence follows good
administration, and the more the national government enters daily life, the more attachment it
earns. -/

namespace Enforcement

/-- Brutus's dilemma, in hypothesis style: every premise is stated, and nothing else is assumed. -/
theorem brutus_dilemma {Law : Type} (Confidence Force Unexecuted Lost : Law → Prop)
    (three_ways : ∀ l, Confidence l ∨ Force l ∨ Unexecuted l)
    (no_confidence : ∀ l, ¬ Confidence l)          -- FACT: the people won't trust strangers
    (force_ends_liberty : ∀ l, Force l → Lost l)   -- MEANING: rule by force is not free rule
    (failure_ends_liberty : ∀ l, Unexecuted l → Lost l) :  -- FACT?: see below
    ∀ l, Lost l := by
  intro l
  rcases three_ways l with h | h | h
  · exact absurd h (no_confidence l)
  · exact force_ends_liberty l h
  · exact failure_ends_liberty l h

/-- Madison's answer to the force horn is arithmetic. One-hundredth of about 3 million souls is
30,000 soldiers, against a militia of 500,000. -/
theorem militia_outnumbers_army : 16 * (3000000 / 100) < 500000 := by decide

/-! Madison's numbers weaken the force horn, and they also weaken the "unexecuted" horn. A
government that can't execute its laws is weak; it isn't a tyranny. In Brutus, the step from
"unexecuted" to "liberty lost" runs through the government turning to force, and the militia
arithmetic blocks that step. So once force fails, the only way left to lose liberty is for the army
to win, which makes the hinge a military fact. Brutus disputes it in later essays (VIII–X) on
peacetime standing armies, where Congress's power to raise them is limited only by its own
judgment. -/

/-- With force blocked, Brutus's conclusion no longer follows: a countermodel in which laws go
unexecuted and liberty stands. -/
theorem without_force_liberty_survives :
    ∃ (Confidence Force Unexecuted Lost : Unit → Prop),
      (∀ l, Confidence l ∨ Force l ∨ Unexecuted l) ∧ (∀ l, ¬ Confidence l) ∧
      (∀ l, Force l → Lost l) ∧ ¬ Lost () :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False,
   fun _ => Or.inr (Or.inr trivial), fun _ h => h, fun _ h => h, fun h => h⟩

/-! ## The squeeze on the Federalists

Hamilton (Fed 27) needs federal attachment high enough that laws run without force. Madison
(Fed 46) needs state attachment high enough that the states can beat a usurping federal government.
Both claims are about the same people's loyalty. Whether both can hold at once depends on one fact
neither essay states: **is loyalty zero-sum?** -/

/-- If loyalty is one quantity split between two governments (out of 100), Hamilton's condition
(federal share over half) and Madison's (state share over half) cannot both hold. -/
theorem zero_sum_squeeze (federal : Nat) (h : federal ≤ 100)
    (hamilton : federal > 50) (madison : 100 - federal > 50) : False := by omega

/-- If people can be attached to both (each measured on its own 0–100 scale), both conditions
can hold. -/
theorem dual_loyalty_window : ∃ federal state : Nat,
    federal ≤ 100 ∧ state ≤ 100 ∧ federal > 50 ∧ state > 50 := ⟨60, 70, by decide⟩

/-! Brutus I argues exactly the zero-sum premise: two legislatures over the same people cannot both
keep their power; one will swallow the other (`Brutus.power_expands`, `Brutus.states_obstruct`).
Federalist 39 and 46 assume dual loyalty: different "agents and trustees of the people" for
different objects.

So the indivisible FACT is: **can a people be loyal to two governments at once, over different
objects, steadily?** Neither side gives evidence that settles it. Later American history (1861)
counts against perfect steadiness, but not against the claim for ordinary times. -/

/-! Madison's fallback (Fed 46 ¶3): if the people do come to prefer the federal government, it will
be because of "manifest and irresistible proofs of a better administration", and that is fine. That
rests on a VALUE: whatever the people come to prefer is legitimate. This is the consent-as-opinion
reading from `Cruxes.lean`. Brutus reads consent as interest: a preference won by "influence and
corruption" (Brutus III ¶13) is not real consent. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Who will the people obey?"
  area := `Areas.government
  partOf := some `Bedrock.record
  source := some {
    author := "Brutus, James Madison and Alexander Hamilton"
    title := "Brutus No. 4; Federalist Nos. 27 and 46"
    date := "1787-1788" }
  question := "If people don't trust a distant government, are its laws carried out by force?"
  says := "Brutus says they must be, or not at all, and either way liberty is lost. Madison answers that the militias outnumber any army."
  steps := [
    { verdict := .follows, by_ := ``brutus_dilemma,
      says := "It follows if a government that can't enforce its laws also ends liberty." },
    { verdict := .fails, by_ := ``without_force_liberty_survives,
      says := "If force fails, that step fails: laws go unenforced and liberty stands." },
    { verdict := .fails, by_ := ``zero_sum_squeeze,
      says := "Hamilton and Madison can't both be right if loyalty is a fixed amount to be shared." },
    { verdict := .follows, by_ := ``dual_loyalty_window,
      says := "They can if people can be loyal to both." }]
  opponent := "A government too weak to carry out its laws invites someone to seize it."
  endings := [
    .fact "Can people be loyal to two governments at once?",
    .fact "Would the militias win?"]

end Enforcement

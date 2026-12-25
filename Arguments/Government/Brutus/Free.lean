import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Table
import Arguments.Government.Brutus.One

/-! Brutus's "free", read through the "free" phrases.

Brutus No. 1 [41–43]: in a free republic "the people give their assent" to the laws, in person or
through representatives who "know the minds of their constituents"; otherwise "the sovereignty is in
a few". That is `Phrases.SharedAffairsGoAsMostWant`: whatever people want, shared matters go the way
most of them want. It is more than an equal say, and it collides with a value Federalist 10 needs. -/

namespace Brutus.Free
open Phrases Cases Power

/-- An equal say isn't Brutus's freedom: with a road that needs everyone to agree, every vote counts the
same, and the majority still can't move it. -/
theorem equal_say_isnt_assent : HasAnEqualSayInSharedAffairs roadNeedsEveryone ∧
    ¬ SharedAffairsGoAsMostWant roadNeedsEveryone :=
  ⟨unanimous_equal_say, by decide⟩

/-- Any rule that ever blocks a majority on a shared matter isn't free in Brutus's sense, whatever the
reason for blocking it. -/
theorem blocking_a_majority_isnt_assent {n : Nat} {I : Type} (s : Situation n I) (w : Wants n I) (i : I)
    (shared : s.line i = .shared) (most : majority w i = true) (blocked : s.rule w i = false) :
    ¬ SharedAffairsGoAsMostWant s := fun free => by
  have := free w i shared; rw [blocked, most] at this; exact absurd this (by decide)

/-- Federalist 10 now needs the value that "the common good beats majorities" (`Whole.need_common_good`).
A paper-money law or a ruinous debt is a shared matter. So a government that keeps the common good
against a majority there is, for Brutus, not free. They disagree about what freedom is, not only about
size: for Madison, liberty is what's left to each person; for Brutus, it's the people's assent on what's
shared. -/
theorem madisons_common_good_isnt_brutus_free {n : Nat} {I : Type} (s : Situation n I)
    (harmsAll : Wants n I → I → Prop)
    -- Madison: some shared matter where most want what harms the common good, and the government stops it
    (stops : ∃ w i, s.line i = .shared ∧ majority w i = true ∧ harmsAll w i ∧ s.rule w i = false) :
    ¬ SharedAffairsGoAsMostWant s :=
  let ⟨w, i, shared, most, _, blocked⟩ := stops
  blocking_a_majority_isnt_assent s w i shared most blocked

/-! ## The record -/

@[argument] def record : Argument where
  title := "The people's assent"
  area := `Areas.government
  partOf := some `Brutus.record
  source := some {
    author := "Brutus"
    title := "Brutus No. 1"
    date := "18 October 1787"
    url := "https://teachingamericanhistory.org/document/brutus-i/" }
  question := "What does Brutus mean by a free government?"
  says := "That shared matters go the way most people want, in person or through representatives who know their minds. That's more than an equal say, and it rules out any government that keeps the common good against a majority, which Federalist 10 now needs. So Brutus and Madison disagree about what freedom is, not only about how big a republic can be."
  steps := [
    { verdict := .splits, by_ := ``equal_say_isnt_assent,
      says := "An equal say and the people's assent come apart: a road that needs everyone gives each an equal vote, and the majority still can't move it." },
    { verdict := .follows, by_ := ``blocking_a_majority_isnt_assent,
      says := "Any rule that ever blocks a majority on a shared matter isn't free in Brutus's sense." },
    { verdict := .follows, by_ := ``madisons_common_good_isnt_brutus_free,
      says := "So Madison's value that the common good beats majorities makes a government unfree, for Brutus, wherever it has to be used." }]
  opponent := "Brutus himself wanted a bill of rights (Brutus No. 2): bounds set to rulers' authority. Most of what he named, such as conscience, criminal trials and searches, is each person's own affairs, which this phrase leaves alone. But a civil jury, a militia over a standing army, and free elections are shared matters he'd also put out of a majority's reach. So his own freedom isn't quite this phrase: on some shared matters, what's enshrined comes first."
  endings := [
    .value "Which common goods should be enshrined, so a majority can't overrule them? Enshrining protects against a passing majority, and also lets whoever reads the charter overrule the people.",
    .meaning "Is Brutus's freedom the people's assent on shared matters except what a charter enshrines? Then he and Madison differ on what to enshrine, not on whether to."]
  adds := [`Phrases.SharedAffairsGoAsMostWant, `Cases.roadNeedsEveryone, `Power.UnanimousRoad]

end Brutus.Free

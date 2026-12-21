import Arguments.Core.Tools
import Arguments.Core.Record

/-! One fact, two verdicts: who wins a large district?

Madison (Fed 10 ¶18): in a large district, votes are "more likely to centre in men who possess
the most attractive merit and the most diffusive and established characters".
Brutus (III ¶13): "Wealth always creates influence"; "the natural aristocracy of the country will
be elected".

They make the same prediction: large districts elect the widely known. They disagree on what being
widely known tracks, merit or wealth, and on whether a body of such people can represent the people.
Hume ("Idea of a Perfect Commonwealth") adds a third answer: tiers of election. Voters judge only
people "not very distant from them in rank or habitation", and those chosen choose the next tier. -/

namespace Selection

/-- Shared FACT. Both texts are taken as asserting it. -/
def SharedPrediction {Cand : Type} (Known Elected : Cand → Prop) : Prop :=
  ∀ c, Elected c → Known c

/-- Madison's conclusion needs a further premise: being known tracks merit. -/
theorem madison {Cand : Type} (Known Elected Merit : Cand → Prop)
    (shared : SharedPrediction Known Elected)
    (fame_tracks_merit : ∀ c, Known c → Merit c) : ∀ c, Elected c → Merit c :=
  fun c h => fame_tracks_merit c (shared c h)

/-- Brutus's conclusion needs a different premise: being known tracks wealth. And a value: a
legislature made only of the wealthy does not represent the people. -/
theorem brutus {Cand : Type} (Known Elected Rich : Cand → Prop)
    (shared : SharedPrediction Known Elected)
    (fame_tracks_wealth : ∀ c, Known c → Rich c) : ∀ c, Elected c → Rich c :=
  fun c h => fame_tracks_wealth c (shared c h)

/-- The two premises are **compatible**: in a world where the rich are exactly the meritorious,
both hold. So the shared prediction can't decide between the sides. Only the correlation between
merit and wealth can. -/
theorem both_can_hold : ∃ (Known Elected Merit Rich : Unit → Prop),
    SharedPrediction Known Elected ∧ (∀ c, Known c → Merit c) ∧ (∀ c, Known c → Rich c) ∧
    Elected () :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True,
   fun _ h => h, fun _ h => h, fun _ h => h, trivial⟩

/-! So the disagreement splits into:
* FACT: in 1787 America, does being widely known track merit, wealth, or both? (Both sides
  probably think "both". Then the question becomes which effect is larger.)
* VALUE/MEANING: even if the rich are the meritorious, is a legislature of them a *representation*?
  On the mirror reading (Brutus III: the representatives are "the sign", the people "the thing
  signified"), no. On the filter reading, yes. This is the mirror-or-filter crux again, now reached
  from the evidence side.

Hume's tiers are a third design that takes something from each. Local voters judge neighbours
(Brutus's "know the representative"), and the tiers do the filtering (Madison's "refine"). Neither
side in 1787 proposed it for the House. Indirect election of Senators by state legislatures
(Fed 39) is a one-tier version. -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Who wins a large district?"
  area := `Areas.government
  partOf := some `Bedrock.record
  source := some {
    author := "James Madison and Brutus"
    title := "Federalist No. 10; Brutus No. 3"
    date := "1787" }
  question := "Do large districts elect the best people or the richest?"
  says := "Both sides predict the same thing: the well known win. They disagree about what being well known shows."
  steps := [
    { verdict := .follows, by_ := ``madison,
      says := "If fame tracks merit, the elected have merit." },
    { verdict := .follows, by_ := ``brutus,
      says := "If fame tracks wealth, the elected are rich." },
    { verdict := .splits, by_ := ``both_can_hold,
      says := "Both can be true at once, so their shared prediction can't settle it." }]
  opponent := "Even if the rich are the most able, a legislature of only the rich doesn't represent anyone else."
  endings := [
    .fact "Does being widely known track merit or wealth?",
    .meaning "Is a legislature unlike its people still a representation of them?"]

end Selection

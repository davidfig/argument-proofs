import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Voting.Phrases

/-! Vote-trading, and the level at which Madison's protection works.

Madison (Federalist 10 ¶20) says a large, diverse society keeps any unjust majority from forming.
Brutus (IV ¶4) says the 65-member House is where the damage happens: there men "act in concert",
"form juntos", and "share the spoils". This file asks two questions:
1. Can minorities that each lose alone trade votes to win together? (Yes.)
2. Does the diversity of the society reach the 65 representatives? (By region, yes; by class, no.)

Part 2 includes one piece I invented, marked INVENTED: a toy House that combines Brutus's
natural-aristocracy claim with Madison's own "local spirit" claim from Federalist 46 ¶4-5. -/

namespace Logrolling
open Phrases

/-- Two measures passed together: each voter gets the sum. -/
def bundle (a b : Measure) : Measure := List.zipWith (· + ·) a b

/-! Thirteen voters: group A (4), group B (4), group C (5). Measure `x` gives A +5 each and costs
everyone else 3. Measure `y` does the same for B. -/
def x : Measure := List.replicate 4 5 ++ List.replicate 9 (-3)
def y : Measure := List.replicate 4 (-3) ++ List.replicate 4 5 ++ List.replicate 5 (-3)

/-- Each measure fails alone: Madison's many-groups protection works when votes are sincere. -/
theorem x_fails : MostGain x = false := by decide
theorem y_fails : MostGain y = false := by decide

/-- If A and B trade votes, the bundle passes 8 to 5. -/
theorem trade_passes : MostGain (bundle x y) = true := by decide

/-- The bundle still does net harm: −14 overall. A and B each gain 2; each member of C loses 6. -/
theorem trade_harms : net (bundle x y) < 0 := by decide

/-! So "many small groups" protects only if trading is hard. Madison's own reason it is hard is
Federalist 10 ¶20: "communication is always checked by distrust in proportion to the number". That
is a claim about how many people have to coordinate. Across a whole society, that number is in the
millions. In Brutus's House, the arithmetic is 33 for a quorum and 17 to pass a law (Brutus III ¶13,
IV ¶4). -/

/-- How many groups of a given size it takes to make a majority of a body of `n`. -/
def groupsNeeded (n size : Nat) : Nat := (n / 2 + 1 + size - 1) / size

/-- Through the people: 3 million voters in blocs of 30,000 need 51 blocs to agree. -/
theorem society_needs_many : groupsNeeded 3000000 30000 = 51 := by decide
/-- In the House: a quorum of 33 needs 17 votes, and with 5-member state delegations, 4 delegations
are enough. -/
theorem house_needs_few : groupsNeeded 33 5 = 4 := by decide

/-! ## Does the society's diversity reach the House?

INVENTED (a toy model built from two claims in the texts):
* Brutus III ¶13: "the natural aristocracy of the country will be elected". Every representative
  is rich.
* Federalist 46 ¶4–5: "A local spirit will infallibly prevail". Each representative votes for their
  own region's interest.

The model: 65 representatives across 13 regions (5 each), every one rich. Each votes for a
measure if it helps their region, or if it helps the rich. -/

structure Rep where
  region : Nat
  rich : Bool

def house : List Rep :=
  (List.range 65).map fun i => { region := i % 13, rich := true }

/-- A measure helps some regions and maybe the rich. -/
structure Bill where
  helpsRegion : Nat → Bool
  helpsRich : Bool

def votesFor (b : Bill) (r : Rep) : Bool := b.helpsRegion r.region || (b.helpsRich && r.rich)

def carries (b : Bill) : Bool := 2 * (house.filter (votesFor b)).length > house.length

/-- A grab by one region (say, a tariff for one state's trade) fails: 5 votes of 65. -/
theorem regional_faction_fails :
    carries { helpsRegion := (· == 0), helpsRich := false } = false := by decide

/-- A measure for the rich carries 65 to 0, even though in the toy country they may be a small
share of the people. -/
theorem class_faction_carries :
    carries { helpsRegion := fun _ => false, helpsRich := true } = true := by decide

/-! Result. Madison's mechanism works against **regional** factions, and the result holds in the
legislature because representatives carry their regions' interests. It does not work against a
**class** faction made of the representatives' own class, because the filter selects all
representatives from one class.

Federalist 10 ¶7 calls property "the most common and durable source of factions". That is the kind
of faction this mechanism does not spread across the legislature. Whether this is a flaw depends on
Crux 3 (one law, two targets): protecting property from the many (Madison's worry) or protecting the
many from the few (Brutus's). -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Trading votes"
  area := `Areas.government
  partOf := some `Bedrock.record
  question := "Can minorities that each lose alone win together?"
  says := "Yes. And a legislature drawn from one class stops a region's grab but not its own class's."
  steps := [
    { verdict := .follows, by_ := ``x_fails,
      says := "Each measure fails alone." },
    { verdict := .fails, by_ := ``trade_passes,
      says := "Traded together, they pass." },
    { verdict := .follows, by_ := ``trade_harms,
      says := "And they do harm overall." },
    { verdict := .follows, by_ := ``house_needs_few,
      says := "In the House, four state delegations are enough. In the country it takes 51 blocs." },
    { verdict := .fails, by_ := ``class_faction_carries,
      says := "A measure for the representatives' own class carries 65 to 0." },
    { verdict := .breaks, by_ := ``bystanders_decide_persecution,
      says := "In this file bystanders vote no. In `Cruxes` they let things through. That's why the two disagreed about whether a lone minority is protected." }]
  opponent := "Trading votes is also how minorities get anything they need."
  endings := [
    .fact "How hard is trading votes in the body that decides?",
    .fact "Do representatives vote for their region or their class?"]
  adds := [`Phrases.MostGain]

end Logrolling

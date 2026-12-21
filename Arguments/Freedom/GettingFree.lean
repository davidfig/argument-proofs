import Arguments.Freedom.Prisoners

/-! Getting free by force.

David agreed that force against the people holding you is excused and force against bystanders isn't,
then asked about the limit: what if they kill everyone holding them? -/

namespace GettingFree
open Phrases Cases Governing

/-- The same people are killed, all of them holding the captive. In one case each death was needed and in the
other the second wasn't. So "they killed them all" leaves out what decides one of these cases, and at least
part of what decides the other. -/
theorem same_killings_different_need :
    killedThemAllAnyway.killed = killedThemAllAndHadTo.killed ∧
    killedThemAllAnyway.holding = killedThemAllAndHadTo.holding ∧
    ¬ EachOneWasNeeded killedThemAllAnyway ∧ EachOneWasNeeded killedThemAllAndHadTo :=
  ⟨rfl, rfl, fun h => absurd (h.2 1 (by decide)) (by decide), had_to_needed⟩

/-- "No more than needed" is two ideas. Going by the front, neither death could be spared. But the back
would have cost one life and not two. -/
theorem needed_isnt_fewest : EachOneWasNeeded tookTheFrontDoor ∧ ¬ NoWayKilledFewer tookTheFrontDoor :=
  ⟨front_needed, back_was_cheaper⟩

/-- "Spare any one of them and they wouldn't have got free" is also true when nothing would have freed them.
The first version of "needed" said only that, so it called a killing that achieved nothing needed. -/
theorem sparing_someone_isnt_enough :
    (∀ p, killedWithNoHope.killed p = true →
      killedWithNoHope.freeBy (fun q => killedWithNoHope.killed q && !(q == p)) = false) ∧
    ¬ EachOneWasNeeded killedWithNoHope := ⟨fun _ _ => rfl, fun h => absurd h.1 (by decide)⟩

@[argument] def record : Argument where
  title := "Killing to get free"
  area := `Areas.governing
  partOf := some `Prisoners.record
  question := "If someone kills everyone who was holding them, is that fair?"
  says := "Not if they were held fairly, and not once they knew they could get out. If they were held wrongly and each death was needed, it may be, and how many is too many is open."
  steps := [
    { verdict := .fails, by_ := ``Governing.it_matters_why_they_were_held,
      says := "First, it matters why they were held. A robber in a fair jail does wrong by killing a guard to get out." },
    { verdict := .follows, by_ := ``Governing.door,
      says := "Killing the one person in the way of getting free is no wrong." },
    { verdict := .fails, by_ := ``Governing.need_isnt_enough,
      says := "\"Whatever it takes\" goes too far. It would allow killing a bystander." },
    { verdict := .fails, by_ := ``Governing.holding_isnt_a_death_sentence,
      says := "\"They had it coming\" goes too far as well. It would allow killing a holder who was no longer stopping them." },
    { verdict := .splits, by_ := ``same_killings_different_need,
      says := "So \"they killed them all\" doesn't settle it. The same killings can all be needed, or not." },
    { verdict := .splits, by_ := ``needed_isnt_fewest,
      says := "\"No more than needed\" is two ideas: nobody could be spared the way they went, or no other way would have killed fewer." },
    { verdict := .breaks, by_ := ``sparing_someone_isnt_enough,
      says := "And the first version of \"needed\" was wrong. It was true of a killing that couldn't get anyone free." },
    { verdict := .undecided, by_ := ``Governing.no_hope_open,
      says := "Killing someone who holds you for life, with no hope of getting free, is open." },
    { verdict := .undecided, by_ := ``Governing.front_door_open,
      says := "So is whether you must go the way that kills fewest." },
    { verdict := .undecided, by_ := ``Governing.had_to_open,
      says := "If every death was needed, whether some number is still too many is open." }]
  opponent := "Someone being held can't know who needs to die. They're frightened, they get one chance, and asking them to count afterwards judges them by what nobody could see at the time."
  endings := [
    .value "Is there a number that's too many when every death is needed?",
    .value "Does it depend on what was taken? A life in slavery may excuse more than a night in a cell.",
    .meaning "Who counts as holding someone? The guard, the owner, the owner's family, the neighbour who brings runaways back?",
    .meaning "What is good reason to believe a death was needed? The model takes it as given."]
  adds := [`Cases.killedTheOneAtTheDoor, `Cases.killedABystander, `Cases.killedThemAllAnyway,
    `Cases.killedThemAllAndHadTo, `Cases.robberKilledAGuard, `Cases.tookTheFrontDoor,
    `Cases.killedWithNoHope, `Phrases.NothingWouldHaveFreedThem, `Phrases.OnlyTheirHolders, `Phrases.EachOneWasNeeded, `Phrases.NoWayKilledFewer]
  stage := .challenged

end GettingFree

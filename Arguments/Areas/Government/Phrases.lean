import Arguments.Core.Tools

/-! Shared phrases about government. The Federalist 10 files each had their own `PeopleMustRule` and
two different things called `IsFaction`, so none of them could check another. -/

namespace Phrases

/-! Two premises more than one argument states. They aren't phrases: each says something about the world or
about what's acceptable, and leaves its words ("popular", "large") to the argument that uses it. They were
phrases until 2026-12-23, which made "democracy" and "large" look defined when nothing defined them.

"Large" is left undefined on purpose. Brutus ("one government over all thirteen states") and Madison
(the "extended sphere" of the Union) point at the same country, so they don't mean two things by it: they
disagree about what its size does. Defining it by its effects, say "too big for word to spread", would
make Brutus's premise true by definition and hide the question of fact. If it's ever defined, it should be
a plain size: how many people, how far apart. -/

/-- VALUE, shared: only a government where the people rule is acceptable. -/
def OnlyIfThePeopleRule {Regime : Type} (acceptable popular : Regime → Prop) : Prop :=
  ∀ r, acceptable r → popular r

/-- FACT, shared: no large country can be governed by its people meeting in person. -/
def TooLargeToMeet {Regime : Type} (large inPerson : Regime → Prop) : Prop :=
  ∀ r, large r → ¬ inPerson r

/-- Madison's: "a number of citizens … united and actuated by some common impulse of passion, or of interest,
adversed to the rights of other citizens, or to the permanent and aggregate interests of the community." -/
@[phrase "faction"]
def GroupThatAbuses {Group : Type} (united sharesPassion sharesInterest againstRights againstCommonGood : Group → Prop)
    (g : Group) : Prop :=
  united g ∧ (sharesPassion g ∨ sharesInterest g) ∧ (againstRights g ∨ againstCommonGood g)

/-- Any organized group with an interest of its own, whether or not it harms anyone: "special interests". -/
@[phrase "faction"]
def OrganizedInterest {Group : Type} (organized sharesInterest : Group → Prop) (g : Group) : Prop :=
  organized g ∧ sharesInterest g

/-- A project that violates someone's rights or harms everyone's good, whoever is behind it. -/
@[phrase "faction"]
def ProjectThatWrongs {Project : Type} (violatesRights harmsCommonGood : Project → Prop)
    (p : Project) : Prop :=
  violatesRights p ∨ harmsCommonGood p

end Phrases

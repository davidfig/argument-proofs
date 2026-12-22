import Arguments.Core.Tools

/-! Shared phrases about government. The Federalist 10 files each had their own `PeopleMustRule` and
two different things called `IsFaction`, so none of them could check another. -/

namespace Phrases

/-- Only a government where the people rule is acceptable. -/
@[phrase "democracy"]
def OnlyIfThePeopleRule {Regime : Type} (acceptable popular : Regime → Prop) : Prop :=
  ∀ r, acceptable r → popular r

/-- No large country can be governed by its people meeting in person. -/
@[phrase "large"]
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

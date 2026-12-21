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

/-- A group with a shared interest that abuses others. -/
@[phrase "faction"]
def GroupThatAbuses {Group : Type} (sharesInterest abuses : Group → Prop) (g : Group) : Prop :=
  sharesInterest g ∧ abuses g

/-- A project that violates someone's rights or harms everyone's good, whoever is behind it. -/
@[phrase "faction"]
def ProjectThatWrongs {Project : Type} (violatesRights harmsCommonGood : Project → Prop)
    (p : Project) : Prop :=
  violatesRights p ∨ harmsCommonGood p

end Phrases

import Arguments.Core.Tools

/-! Being treated as an equal.

`Areas/Power` records who decides. This records what a decision treats people *as*, which power
alone can't say (`Schools/AddingNotTaking.lean`). Two groups, `true` and `false`. -/

/-- What sorted people into what they get. -/
inductive Ground where
  | whoTheyAre | whatTheyNeed | whereTheyLive
  deriving DecidableEq

/-- A decision about two groups. -/
structure Decision where
  /-- How good what each group gets is. -/
  gets : Bool → Nat
  ground : Ground
  /-- Whether each group had a say. -/
  heard : Bool → Bool

namespace Phrases

/-- What each group gets is as good as what the other gets. -/
@[phrase "equal"]
def GetJustAsGood (d : Decision) : Prop := d.gets true = d.gets false

/-- They're sorted by who they are, whatever they get. -/
@[phrase "equal"]
def SortedByWho (d : Decision) : Prop := d.ground = .whoTheyAre

/-- Everyone affected had a say. -/
@[phrase "equal"]
def EveryoneHeard (d : Decision) : Prop := ∀ g, d.heard g = true

end Phrases

/-! ## Cases -/

namespace Cases

/-- Two schools, just as good, and which one you go to depends on your race. CLEAR: each group has
a complaint. -/
@[clear_case] def separateSchools : Decision := ⟨fun _ => 1, .whoTheyAre, fun _ => true⟩

/-- The bus stops nearer to the children who can't walk far. CLEAR: nobody has a complaint, though
they don't get the same. -/
@[clear_case] def busRoute : Decision := ⟨fun g => if g then 2 else 1, .whatTheyNeed, fun _ => true⟩

/-- Everyone gets the same, and one group had no say. OPEN. -/
@[open_case] def residentWithNoVote : Decision := ⟨fun _ => 1, .whatTheyNeed, fun g => g⟩

/-- Schools are better in one part of town, and children go where they live. OPEN. -/
@[open_case] def betterSchoolsAcrossTown : Decision :=
  ⟨fun g => if g then 2 else 1, .whereTheyLive, fun _ => true⟩

end Cases

import Arguments.Areas.Governing.Rule.Phrases

/-! ## What stops the next ruler

How someone rules today says nothing about what happens when somebody worse takes over. So this records whose
objections would remove a ruler. It can't say "a bad ruler is removed" and leave it there: somebody has to
decide that they're bad, and do something about it, and that somebody may be on the ruler's side. -/

/-- Why someone has no say, if there's a reason that isn't about who they are. -/
inductive Excuse where
  | noExcuse
  /-- They're only passing through. -/
  | visiting
  /-- They're too young, and will have a say when they're older. -/
  | tooYoung
  /-- They could have a say, at a price they don't want to pay. -/
  | couldJoin
  deriving DecidableEq

/-- How a country or town is ruled, for one person who's in it. It isn't meant for a shop or a club: leaving a
job isn't like leaving home. "The ruler" is whoever has the power, which may not be whoever wears the crown. -/
structure Regime (n : Nat) where
  /-- Is the ruler removed, given who moves against them? -/
  removed : (Fin n → Bool) → Bool
  /-- Whether the ruler they have now rules badly. -/
  badlyNow : Bool
  person : Fin n
  excuse : Excuse
  /-- If somebody else does the removing, such as a parliament, are they replaced, given who moves against them? -/
  keepersReplaced : (Fin n → Bool) → Bool := fun _ => false
  /-- Who will back the ruler whatever happens. -/
  alwaysBacks : Fin n → Bool := fun _ => false
  /-- Who would learn that the ruler was ruling badly. Unless a case says otherwise, everyone would. -/
  learns : Fin n → Bool := fun _ => true
  /-- Who would also know that enough others had learned for moving against the ruler to be worth it. -/
  knowsOthersKnow : Fin n → Bool := fun _ => true

/-- A place where nobody can replace whoever does the removing, and nobody's mind is made up. -/
@[reducible] def Regime.of {n : Nat} (removed : (Fin n → Bool) → Bool) (badlyNow : Bool) (person : Fin n)
    (excuse : Excuse) : Regime n := { removed, badlyNow, person, excuse }

namespace Phrases
variable {n : Nat} (g : Regime n)

/-- The ruler they have now rules well. -/
@[phrase "good government"]
def RuledWellNow : Prop := g.badlyNow = false

/-- If at least three quarters of the people objected, the ruler would go, or whoever is
meant to remove them would, whoever the rest are. So a few friends can't keep a bad ruler in. -/
@[phrase "good government"]
def ABadRulerWouldGo : Prop := ∀ w, 3 * n ≤ 4 * count w →
  g.removed w = true ∨ g.keepersReplaced w = true

/-- This person's objection would change something: whether the ruler goes, or whether those who can remove the
ruler do. -/
def Tips (w : Fin n → Bool) (p : Fin n) : Prop :=
  g.removed w ≠ g.removed (fun q => if q = p then !(w q) else w q) ∨
    g.keepersReplaced w ≠ g.keepersReplaced (fun q => if q = p then !(w q) else w q)

/-- There's some way for the others to divide that leaves it up to this person. -/
def VoiceCounts (p : Fin n) : Prop := ∃ w, Tips g w p

/-- They have a say in who rules. -/
@[phrase "good government"]
def HasASayInWhoRules : Prop := VoiceCounts g g.person

/-- Asked of someone who isn't one of them: their objection could still tip it, given the people who will back the ruler whatever happens. -/
@[phrase "good government"]
def CouldEverTipIt : Prop := ∃ w, (∀ p, g.alwaysBacks p = true → w p = false) ∧ Tips g w g.person

/-- Who would move against a bad ruler: those who learn of it, and know others have too. -/
def movers : Fin n → Bool := fun p => g.learns p && g.knowsOthersKnow p

/-- If the ruler ruled badly, those who would find out, and know that others had, would be enough to
remove them, or to replace whoever is meant to. Brutus No. 1: the power to remove a ruler is no power if
nobody would know to use it (accepted by the library's owner, 2026-12-23). -/
@[phrase "answerable"]
def CalledToAccount : Prop :=
  g.removed (movers g) = true ∨ g.keepersReplaced (movers g) = true

instance (g : Regime 5) : Decidable (CalledToAccount g) := by unfold CalledToAccount; infer_instance

/-- At least three quarters would learn the ruler was ruling badly, and know that others had. -/
def WordWouldGetOut : Prop := 3 * n ≤ 4 * count (movers g)

/-- Where everyone would hear, a rule that would remove a bad ruler does. -/
theorem called_when_all_hear (all : ∀ p, movers g p = true) (safe : ABadRulerWouldGo g) : CalledToAccount g := by
  have e : movers g = fun _ => true := funext all
  unfold CalledToAccount; rw [e]
  exact safe _ (by simp [count]; omega)

/-- Others have a say in who rules, and they don't. -/
@[phrase "excluded"]
def LeftOutOfASayOthersHave : Prop := ¬ HasASayInWhoRules g ∧ ∃ p, VoiceCounts g p

end Phrases

/-! ## Cases -/

namespace Cases
open Phrases

/-! ### Who comes next -/

/-- Nothing removes the ruler. -/
def nothingRemovesThem : (Fin 5 → Bool) → Bool := fun _ => false
/-- They go if most people object. -/
def mostCanRemoveThem : (Fin 5 → Bool) → Bool := fun w => decide (5 < 2 * count w)
/-- They go if most of the first three object. The other two aren't asked. -/
def onlySomeAreAsked : (Fin 5 → Bool) → Bool := fun w =>
  (w 0 && w 1) || (w 0 && w 2) || (w 1 && w 2)
/-- They go only if every single person objects, their own friends too. -/
def onlyIfEveryoneObjects : (Fin 5 → Bool) → Bool := fun w => decide (count w = 5)
/-- A council removes them if most of the council wants to. Who's on it can be anyone, and any number. -/
def councilDecides {n : Nat} (council : Fin n → Bool) : (Fin n → Bool) → Bool := fun w =>
  decide (count council < 2 * count fun p => w p && council p)
/-- Every ruler goes when their time is up, and nobody is asked. -/
def everyoneGoesOnTime : (Fin 5 → Bool) → Bool := fun _ => true

/-- An island with a hereditary governor who rules well. The courts are fair, people may leave, most are
content, and nothing stops the next governor. CLEAR: a complaint. Being content isn't the test: the son may
not be like the father. Ruled by the library's owner, 2026-12-21. -/
@[clear_case] def goodHereditaryGovernor : Regime 5 := .of nothingRemovesThem false 4 .noExcuse
/-- The same island when the son takes over and rules badly. CLEAR: a complaint. -/
@[clear_case] def theBadSon : Regime 5 := .of nothingRemovesThem true 4 .noExcuse
/-- A bad ruler who goes only if every person objects, and who has one friend. CLEAR: a complaint. On paper
they can be removed, and everyone's objection counts. -/
@[clear_case] def badRulerWithOneFriend : Regime 5 := .of onlyIfEveryoneObjects true 4 .noExcuse
/-- A visitor in a place with a bad ruler nothing can remove. CLEAR: a complaint. Being a visitor is a reason
not to have a vote. It's no reason for nothing to protect you. -/
@[clear_case] def visitorUnderTheBadSon : Regime 5 := .of nothingRemovesThem true 4 .visiting
/-- A bad ruler whom most people could vote out, where nobody's mind is made up. CLEAR: no complaint about
having no say. -/
@[clear_case] def badlyRuledButCanVote : Regime 5 := .of mostCanRemoveThem true 4 .noExcuse
/-- Others vote and they're refused, for who they are. CLEAR: a complaint. -/
@[clear_case] def refusedTheVote : Regime 5 := .of onlySomeAreAsked false 4 .noExcuse
/-- A tourist with no vote where they're visiting. CLEAR: no complaint. -/
@[clear_case] def touristWithNoVote : Regime 5 := .of onlySomeAreAsked false 4 .visiting
/-- Someone two years short of the voting age. OPEN. -/
@[open_case] def tooYoungToVote : Regime 5 := .of onlySomeAreAsked false 4 .tooYoung
/-- Someone who has lived there for decades and could vote if they gave up their first citizenship. OPEN. -/
@[open_case] def voteAtAPrice : Regime 5 := .of onlySomeAreAsked false 4 .couldJoin
/-- Nobody votes. A council of two can remove a governor, and nobody else chose them or can remove them. CLEAR:
a complaint. The council can side with a bad governor, and then it's the same as having no council. Ruled by
the library's owner, 2026-12-21. -/
@[clear_case] def protectedByACouncil : Regime 5 :=
  .of (councilDecides fun p => decide (p.val < 2)) false 4 .noExcuse
/-- The same council, but most people can replace it, like a parliament that can dismiss a prime minister.
CLEAR: no complaint about having no say. -/
@[clear_case] def electedCouncil : Regime 5 where
  removed := councilDecides fun p => decide (p.val < 2)
  badlyNow := false
  person := 4
  excuse := .noExcuse
  keepersReplaced := mostCanRemoveThem
/-- Everyone votes, and three of the five back a bad ruler whatever happens. The other two can vote, and never
win. CLEAR: a complaint. Their vote is a say on paper only. Ruled by the library's owner, 2026-12-21. -/
@[clear_case] def alwaysOutvoted : Regime 5 where
  removed := mostCanRemoveThem
  badlyNow := true
  person := 4
  excuse := .noExcuse
  alwaysBacks := fun p => decide (p.val < 3)
/-- Every governor goes after a year, whatever anyone thinks, and the next is picked by lot. OPEN: nobody has
to be trusted to remove a bad one, and nobody has a say. -/
@[open_case] def governorsGoOnTime : Regime 5 := .of everyoneGoesOnTime false 4 .noExcuse

/-! ### Who would hear (Brutus No. 1, ¶26 and ¶28) -/

/-- Most people can vote the ruler out, and the misconduct would be in every paper. Everyone would
know, and know that everyone else did. CLEAR: answerable. -/
@[clear_case] def votedOutAndEveryoneHears : Regime 5 := .of mostCanRemoveThem true 4 .noExcuse

/-- Most people can vote the ruler out, but the misconduct happens far away and nobody would hear of
it. CLEAR: not answerable, whatever the rule says, and a complaint about having no say. -/
@[clear_case] def votedOutButNobodyHears : Regime 5 :=
  { (Regime.of mostCanRemoveThem true 4 .noExcuse : Regime 5) with
    learns := fun _ => false, knowsOthersKnow := fun _ => false }

/-- Most people can vote the ruler out, and everyone would hear, but each would hear alone and
think they were the only one who minded: Brutus's Georgia and New Hampshire. CLEAR: not answerable.
Whether a real country is like this is a question of fact, and it's Brutus's premise, not this case. -/
@[clear_case] def everyoneHearsAlone : Regime 5 :=
  { (Regime.of mostCanRemoveThem true 4 .noExcuse : Regime 5) with knowsOthersKnow := fun _ => false }

/-- Most people can vote the ruler out, and three of the five would hear, and know the others had. CLEAR:
answerable. Three is most of five, and that's all the vote needs. -/
@[clear_case] def threeOfFiveHear : Regime 5 :=
  { (Regime.of mostCanRemoveThem true 4 .noExcuse : Regime 5) with learns := fun p => decide (p.val < 3) }

end Cases

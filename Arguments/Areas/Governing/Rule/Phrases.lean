import Arguments.Core.Tools
import Arguments.Areas.Power.Phrases

/-! Being ruled: do the people who can overrule you have to answer to you?

`Areas/Power` asks how many people it would take to overrule someone, and no number turned out to be
enough (`Ideas.Free.no_number_is_enough`). This asks something else: what is done to whom, and whose
objection can stop it. -/

/-! ## Who a legal system jails

Looking at one prisoner, you'd have to know the truth to tell whether they belong there. So this asks
about the whole system instead: who would it jail, for every kind of person it might have in front of it? -/

/-- What someone really did. -/
inductive Deed where
  | nothing
  /-- They spoke, wrote or gathered against the people in charge. -/
  | spokeOut
  /-- They took from someone, or hurt them. -/
  | tookFromOthers
  /-- They knowingly put others in danger, as a drunk driver does. -/
  | riskedOthers
  /-- They held back their part of what everyone pays for, as a tax cheat does. -/
  | keptBackTheirShare
  /-- They used force against people holding them wrongly, no more than it took to get free. -/
  | foughtBack
  deriving DecidableEq

/-- Whether the system would jail someone, given what they really did and whether they're out of favor:
a critic of the people in charge, or of the wrong race or faith. -/
abbrev Justice := Deed → (outOfFavor : Bool) → Bool

/-- The deeds nearly everyone agrees you can be jailed for. -/
def clearWrongs : Deed → Bool
  | .tookFromOthers => true | .riskedOthers => true | _ => false



namespace Phrases

/-- It only jails people who really did something on the list. So it lets the innocent go, critics too.
This is an ideal. Every real court makes mistakes, and how many are too many isn't settled here. -/
@[phrase "just"]
def OnlyJailsFor (list : Deed → Bool) (j : Justice) : Prop := ∀ d c, j d c = true → list d = true

/-- For the same deed, someone out of favor is treated like anyone else. -/
@[phrase "just"]
def WhoTheyAreMakesNoDifference (j : Justice) : Prop := ∀ d, j d true = j d false

/-- Both: only for what's on the list, and whoever is out of favor is treated like anyone else. -/
@[phrase "just"]
def FairLaw (list : Deed → Bool) (j : Justice) : Prop :=
  OnlyJailsFor list j ∧ WhoTheyAreMakesNoDifference j

end Phrases

/-- Something done to people by whoever is in charge. -/
structure Act (n : Nat) where
  /-- Whose own affairs it takes out of their hands. -/
  takesOwn : Fin n → Bool
  /-- To whom it gives their own affairs back. -/
  returnsOwn : Fin n → Bool
  /-- Who is left worse off by it, in any way. -/
  costs : Fin n → Bool
  /-- Who has to follow it, on paper. -/
  binds : Fin n → Bool
  /-- The legal system it's done through, if it's done through one. -/
  through : Option Justice := none
  /-- Who would endanger others, through no fault of their own, as with a disease. -/
  endangers : Fin n → Bool := fun _ => false
  /-- How much what the society provides for everyone is worth altogether. -/
  shared : Nat := 1
  /-- How much of that worth each person is kept from. Not wanting something isn't being kept from it. -/
  keptFrom : Fin n → Nat := fun _ => 0

/-- Given what's being done and who objects, is it stopped? This is the whole of who answers to whom. -/
abbrev Stops (n : Nat) := Act n → (Fin n → Bool) → Bool

/-- One person, what's being done, and whose objection could stop it. -/
structure Ruled (n : Nat) where
  act : Act n
  stops : Stops n
  person : Fin n

namespace Phrases
variable {n : Nat} (r : Ruled n)

/-- Whoever is in charge answers to somebody: there's some objection that would stop them. -/
@[phrase "answerable"]
def SomebodyCouldStopThem : Prop := ∃ w, r.stops r.act w = true

/-- This person's objection can count: there's a way for the others to divide that leaves it up to them. -/
@[phrase "answerable"]
def TheirObjectionCanDecide : Prop := ∃ w, w r.person = true ∧
  r.stops r.act w = true ∧ r.stops r.act (fun q => w q && !(q == r.person)) = false

/-- Everyone the act costs could stop it, if they all objected and nobody else did. -/
@[phrase "answerable"]
def ThoseItCostsCouldStopIt : Prop := r.stops r.act r.act.costs = true

/-- The people in charge have to follow it too: it binds everyone alike, on paper. -/
@[phrase "answerable"]
def TheSameRuleBindsEveryone : Prop := ∀ p, r.act.binds p = true

/-- Anyone who would lose control of their own affairs can stop it, whatever the others think. -/
@[phrase "answerable"]
def WhoeverLosesTheirOwnCouldStopIt : Prop :=
  ∀ p, r.act.takesOwn p = true → ∀ w, w p = true → r.stops r.act w = true

/-- It's done through a legal system that's fair, on this list of what people may be jailed for. -/
def DoneByFairLaw (list : Deed → Bool) : Prop := ∃ j, r.act.through = some j ∧ FairLaw list j

/-- Nobody's own affairs can be taken over against their will, except by a fair legal system. -/
@[phrase "answerable"]
def NobodysOwnCanBeTakenExceptByFairLaw : Prop :=
  DoneByFairLaw r clearWrongs ∨ WhoeverLosesTheirOwnCouldStopIt r

/-- They're kept from everything the society provides for everyone to share. -/
@[phrase "excluded"]
def ShutOutOfWhatIsShared : Prop := 0 < r.act.shared ∧ r.act.keptFrom r.person = r.act.shared

end Phrases

/-! ## Cases

Five people. Three and four are a minority; zero, one and two usually agree with each other. -/

namespace Cases
open Phrases

open Phrases

def theMinority : Fin 5 → Bool := fun p => decide (3 ≤ p.val)
def theOwners : Fin 5 → Bool := fun p => decide (p.val ≤ 1)
def everyone : Fin 5 → Bool := fun _ => true
def nobody : Fin 5 → Bool := fun _ => false

/-- Two people are made slaves. -/
def enslaving : Act 5 where
  takesOwn := theMinority
  returnsOwn := nobody
  costs := theMinority
  binds := theMinority
/-- Two people's slaves are freed. It costs the owners, and takes nothing that's their own affair. -/
def freeing : Act 5 where
  takesOwn := nobody
  returnsOwn := theMinority
  costs := theOwners
  binds := everyone
/-- "Nobody may practise this religion", where only two people do. -/
def banningTheirFaith : Act 5 where
  takesOwn := theMinority
  returnsOwn := nobody
  costs := theMinority
  binds := everyone
/-- What's shared is worth ten, and the minority is kept from `k` of it. -/
def keepingBack (k : Nat) : Act 5 where
  takesOwn := nobody
  returnsOwn := nobody
  costs := theMinority
  binds := everyone
  shared := 10
  keptFrom := fun p => if theMinority p then k else 0
/-- Everything goes to the majority's side of town: the roads, the schools, the water. -/
def everythingElsewhere : Act 5 := keepingBack 10

def justTheFifth : Fin 5 → Bool := fun p => p == 4
/-- Someone is jailed by a legal system. -/
def jailing (j : Justice) : Act 5 where
  takesOwn := justTheFifth
  returnsOwn := nobody
  costs := justTheFifth
  binds := everyone
  through := some j
/-- Someone with a dangerous disease is kept at home, as anyone would be. -/
def quarantine : Act 5 where
  takesOwn := justTheFifth
  returnsOwn := nobody
  costs := justTheFifth
  binds := everyone
  endangers := justTheFifth

/-- It jails people who took from others or knowingly endangered them, whoever they are. -/
def jailsWrongdoers : Justice := fun d _ => clearWrongs d
/-- It also jails anyone who speaks against the people in charge. -/
def jailsSpeech : Justice := fun d _ => clearWrongs d || d == .spokeOut
/-- It also jails critics who did nothing, by charging them with something else. -/
def framesCritics : Justice := fun d c => clearWrongs d || c
/-- It jails the guilty, but only if they're critics. Everyone else is let off. -/
def singlesOutCritics : Justice := fun d c => clearWrongs d && c
/-- It also jails people who used force against those who took over their lives. -/
def jailsResisters : Justice := fun d _ => clearWrongs d || d == .foughtBack
/-- It also jails tax cheats. -/
def jailsTaxCheats : Justice := fun d _ => clearWrongs d || d == .keptBackTheirShare

/-- One person can stop it, and nobody else can. -/
def onlyStoppedBy (p : Fin 5) : Stops 5 := fun _ w => w p
/-- It's stopped if more than half object. -/
def stoppedByMost : Stops 5 := fun _ w => decide (5 < 2 * count w)
/-- It's also stopped whenever someone objects to losing their own affairs. This is an ideal: a court with
no judge to be wrong, no delay, and nobody able to overrule it. -/
def courtNobodyCanOverride : Stops 5 := fun a w =>
  stoppedByMost a w || (List.finRange 5).any fun p => a.takesOwn p && w p
/-- The court only acts if its judge, one of the majority, objects too. -/
def withTheirJudge : Stops 5 := fun a w => stoppedByMost a w || (courtNobodyCanOverride a w && w 0)

/-- A slave whose owner answers to nobody. CLEAR: a complaint. -/
@[clear_case] def ownedOutright : Ruled 5 := ⟨enslaving, fun _ _ => false, 4⟩

/-- A slave whose overseer answers to the owner. CLEAR: a complaint. -/
@[clear_case] def underAnOverseer : Ruled 5 := ⟨enslaving, onlyStoppedBy 0, 4⟩

/-- Two people with votes like everyone else's can be made slaves if most people don't object.
CLEAR: a complaint. -/
@[clear_case] def couldBeVotedIntoSlavery : Ruled 5 := ⟨enslaving, stoppedByMost, 4⟩

/-- A religion only a minority practises can be banned for everyone. CLEAR: a complaint. -/
@[clear_case] def theirFaithCouldBeBanned : Ruled 5 := ⟨banningTheirFaith, stoppedByMost, 4⟩

/-- There's a court, but it only acts if a judge from the majority agrees. CLEAR: a complaint. It's
the kind owner again: they're safe as long as the judge is good. -/
@[clear_case] def theirJudgeDecides : Ruled 5 := ⟨enslaving, withTheirJudge, 4⟩

/-- Anyone about to lose control of their own life can have it stopped, every time. CLEAR: no complaint.
No real court is like this. Each one falls somewhere between this and `theirJudgeDecides`. -/
@[clear_case] def aCourtThatNeverFails : Ruled 5 := ⟨enslaving, courtNobodyCanOverride, 4⟩

/-- A slave owner, outnumbered, whose slaves can be freed. CLEAR: no complaint, though it costs them
and they can't stop it. -/
@[clear_case] def slaveOwnerOutvoted : Ruled 5 := ⟨freeing, stoppedByMost, 0⟩

/-- A robber or a drunk driver, jailed by a system that never makes mistakes, lets the innocent go and treats critics like anyone
else. CLEAR: no complaint about how they're ruled. They're governed, and nobody owns them. -/
@[clear_case] def jailedByAFairLaw : Ruled 5 := ⟨jailing jailsWrongdoers, stoppedByMost, 4⟩

/-- Someone who lives where speaking against the people in charge gets you jailed. CLEAR: a complaint. -/
@[clear_case] def jailedForSpeaking : Ruled 5 := ⟨jailing jailsSpeech, stoppedByMost, 4⟩

/-- Someone who lives where critics are jailed for things they didn't do. CLEAR: a complaint. -/
@[clear_case] def criticsAreFramed : Ruled 5 := ⟨jailing framesCritics, stoppedByMost, 4⟩

/-- Someone who lives where only critics are jailed for what others get away with. CLEAR: a complaint, even
for those who are guilty. -/
@[clear_case] def criticsAreSingledOut : Ruled 5 := ⟨jailing singlesOutCritics, stoppedByMost, 4⟩

/-- Someone who can be jailed for getting free of people who had taken over their life, though they used no
more force than it took and only against those people. CLEAR: a complaint. Ruled by the library's owner,
2026-12-21. -/
@[clear_case] def jailedForFightingBack : Ruled 5 := ⟨jailing jailsResisters, stoppedByMost, 4⟩


/-- Someone who can be jailed for not paying their share. OPEN: it hurts nobody in particular. -/
@[open_case] def jailedForNotPaying : Ruled 5 := ⟨jailing jailsTaxCheats, stoppedByMost, 4⟩

/-- Someone who did nothing wrong can be kept at home so others don't catch a disease. OPEN. -/
@[open_case] def keptHomeWhenIll : Ruled 5 := ⟨quarantine, stoppedByMost, 4⟩

/-- A minority with votes, whose own lives are safe, is kept from everything everyone shares, because
they lose every vote. CLEAR: a complaint. It isn't slavery, since nobody controls their lives, but it's
close to apartheid in this one way: they're shut out of what the society provides. (Apartheid also took
the vote and control over people's lives.) Ruled by David, 2026-12-21. -/
@[clear_case] def shutOutOfEverythingShared : Ruled 5 := ⟨everythingElsewhere, courtNobodyCanOverride, 4⟩

/-- The same minority loses one vote in ten. CLEAR: no complaint. That's politics. -/
@[clear_case] def losesNowAndThen : Ruled 5 := ⟨keepingBack 1, courtNobodyCanOverride, 4⟩

/-- They're left the worst tenth of what's shared: a bench, while others get the schools and the water.
Real apartheid was more like this than like getting nothing. OPEN: where does losing turn into being shut out? -/
@[open_case] def leftTheWorstTenth : Ruled 5 := ⟨keepingBack 9, courtNobodyCanOverride, 4⟩

end Cases

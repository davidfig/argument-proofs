import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Core.Weigh
import Arguments.Areas.Government.Phrases

/-! Brutus No. 1 (18 October 1787), the Anti-Federalist reply to the large-republic idea, by meaning.

The essay has two parts. First, the Constitution would in practice merge the states into one
government. Second, one free government can't work over a country this large, for four separate
reasons, each enough by itself: representation, diversity, enforcing the laws, and accountability.

The vocabulary is the fields of `World`, and each premise is a documented definition about a
world, so each reason is one statement, "in every world where these premises hold, the
Constitution is unacceptable", and its proof shows which premises it uses. That's what `#weigh`
needs to weigh the four reasons as separate routes to one conclusion (the bottom of the file).

Text: https://teachingamericanhistory.org/document/brutus-i/ (numbers in brackets refer to the
outline of the essay in the vault note). -/

namespace Brutus

/-- The words the essay uses. -/
structure World where
  /-- Ways of governing. -/
  Regime : Type
  /-- The government the Constitution would set up. -/
  us : Regime
  /-- One government over a very large, growing territory. -/
  Large : Regime → Prop
  /-- A form of government we can accept. -/
  Acceptable : Regime → Prop
  /-- The people give their assent to the laws [42]. -/
  Free : Regime → Prop
  /-- The government can transact its business and carry out its laws. -/
  Acts : Regime → Prop
  /-- Congress's powers are broad enough to absorb the states. -/
  CanAbsorb : Regime → Prop
  /-- The state governments are in the federal government's way. -/
  StatesObstruct : Regime → Prop
  /-- The states become one government. -/
  Consolidated : Regime → Prop
  /-- The people meet in person to decide. -/
  InPerson : Regime → Prop
  /-- The representatives know their constituents' minds and voice them. -/
  RepsKnowMinds : Regime → Prop
  /-- The legislature is too big to do business. -/
  TooMany : Regime → Prop
  /-- The people's manners, sentiments and interests differ. -/
  Diverse : Regime → Prop
  /-- A standing army carries out the laws. -/
  ArmyEnforces : Regime → Prop
  /-- Citizens turn out to help carry out the laws. -/
  CitizensSupport : Regime → Prop
  /-- The people trust their rulers. -/
  Confidence : Regime → Prop
  /-- The people know their rulers and their conduct. -/
  KnowRulers : Regime → Prop
  /-- The people can call their officers to account. -/
  Answerable : Regime → Prop
  /-- Those in power abuse it. -/
  Abused : Regime → Prop

variable (w : World)

/-- VALUE: government must be free: "a full, fair, and equal representation of the people" [32]. -/
def MustBeFree : Prop := ∀ r, w.Acceptable r → w.Free r
/-- VALUE: a government must be able to govern [46, 49, 60]. -/
def MustAct : Prop := ∀ r, w.Acceptable r → w.Acts r

/-! ## Part 1: the states would be swallowed [7–30] -/

/-- FACT (the text): federal law is supreme, Congress may pass laws "necessary and proper", and its
taxing power has no limit, so its powers are broad enough to absorb the states [7–27]. -/
def PowersReachEverything : Prop := w.CanAbsorb w.us
/-- FACT: the state governments would be in the federal government's way: "a clog upon the
wheels" [28]. -/
def StatesInTheWay : Prop := w.StatesObstruct w.us
/-- FACT: power is always used to grow: "if they may do it, it is pretty certain they will"
[29–30]. -/
def PowerExpands : Prop := ∀ r, w.CanAbsorb r → w.StatesObstruct r → w.Consolidated r
/-- FACT: one government over all thirteen states governs a very large territory [45, 48]. -/
def OneGovernmentIsLarge : Prop := w.Consolidated w.us → w.Large w.us

theorem one_large_government (reach : PowersReachEverything w) (inTheWay : StatesInTheWay w)
    (expands : PowerExpands w) (large : OneGovernmentIsLarge w) : w.Large w.us :=
  large (expands w.us reach inTheWay)

/-! ## Part 2, reason 1: representation [39–46] -/

/-- MEANING: when the people don't meet in person, they assent only through representatives who
know their minds; otherwise "the sovereignty is in a few" [41–43]. -/
def AssentThroughKnowingReps : Prop := ∀ r, w.Free r → ¬ w.InPerson r → w.RepsKnowMinds r
/-- FACT: the people of a large country can't meet in person [39–40]. -/
def LargeCannotMeet : Prop := Phrases.TooLargeToMeet w.Large w.InPerson
/-- FACT: in a large country, enough representatives to know the people's minds is a great many
[44–46]. -/
def KnowingRepsAreMany : Prop := ∀ r, w.Large r → w.RepsKnowMinds r → w.TooMany r
/-- FACT: a legislature that large can't transact business [46]. -/
def TooManyCannotAct : Prop := ∀ r, w.TooMany r → ¬ w.Acts r

/-! ## Part 2, reason 2: diversity [47–49] -/

/-- FACT: a large country is a diverse one: many climates, productions and interests [48]. -/
def LargeIsDiverse : Prop := ∀ r, w.Large r → w.Diverse r
/-- FACT: a legislature of "heterogeneous and discordant principles" can't act with "care or
decision" [47, 49]. -/
def DiversityParalyses : Prop := ∀ r, w.Diverse r → ¬ w.Acts r

/-! ## Part 2, reason 3: enforcing the laws [50–60] -/

/-- FACT: laws are carried out either by an army or by citizens who support them [51]. -/
def ArmyOrCitizens : Prop := ∀ r, w.Acts r → w.ArmyEnforces r ∨ w.CitizensSupport r
/-- MEANING: a standing army carrying out the laws ends freedom: rule "at the point of the
bayonet" [52–54, 60]. -/
def ArmyEndsFreedom : Prop := ∀ r, w.ArmyEnforces r → ¬ w.Free r
/-- FACT: citizens support only rulers they trust [54–56]. -/
def SupportNeedsConfidence : Prop := ∀ r, w.CitizensSupport r → w.Confidence r
/-- FACT: trust comes from knowing the rulers and being able to remove them [57]. -/
def ConfidenceNeedsKnowing : Prop := ∀ r, w.Confidence r → w.KnowRulers r
/-- FACT: across a continent, people know very few of their rulers [58–59]. -/
def DistanceMakesStrangers : Prop := ∀ r, w.Large r → ¬ w.KnowRulers r

/-! ## Part 2, reason 4: accountability [61–64] -/

/-- VALUE: power must not be abused [64]. -/
def NoAbuse : Prop := ∀ r, w.Acceptable r → ¬ w.Abused r
/-- FACT: in a very large republic the great officers "would soon become above the control of the
people" [62–63]. -/
def DistanceEscapesControl : Prop := ∀ r, w.Large r → ¬ w.Answerable r
/-- FACT: power nobody can call to account is abused: everyone with power "is ever disposed to
increase it" [29, 63–64]. -/
def UnanswerablePowerAbused : Prop := ∀ r, ¬ w.Answerable r → w.Abused r

/-! ## The conclusion, four ways [65–66]

Each reason is a separate route to the same conclusion. Each also needs Part 1: the reasons are
about a large government, and only Part 1 says the Constitution sets one up. -/

/-- Reason 1: a free large republic needs too many representatives to do business. -/
def ByRepresentation : Prop := ∀ w : World,
  MustBeFree w → MustAct w →
  PowersReachEverything w → StatesInTheWay w → PowerExpands w → OneGovernmentIsLarge w →
  AssentThroughKnowingReps w → LargeCannotMeet w → KnowingRepsAreMany w → TooManyCannotAct w →
  ¬ w.Acceptable w.us

/-- Reason 2: a large republic is too diverse to act. -/
def ByDiversity : Prop := ∀ w : World,
  MustAct w →
  PowersReachEverything w → StatesInTheWay w → PowerExpands w → OneGovernmentIsLarge w →
  LargeIsDiverse w → DiversityParalyses w →
  ¬ w.Acceptable w.us

/-- Reason 3: a large republic can enforce its laws only with an army. -/
def ByEnforcement : Prop := ∀ w : World,
  MustBeFree w → MustAct w →
  PowersReachEverything w → StatesInTheWay w → PowerExpands w → OneGovernmentIsLarge w →
  ArmyOrCitizens w → ArmyEndsFreedom w → SupportNeedsConfidence w → ConfidenceNeedsKnowing w →
  DistanceMakesStrangers w →
  ¬ w.Acceptable w.us

/-- Reason 4: in a large republic the officers escape the people's control. -/
def ByAccountability : Prop := ∀ w : World,
  NoAbuse w →
  PowersReachEverything w → StatesInTheWay w → PowerExpands w → OneGovernmentIsLarge w →
  DistanceEscapesControl w → UnanswerablePowerAbused w →
  ¬ w.Acceptable w.us

theorem by_representation : ByRepresentation :=
  fun w free act reach inTheWay expands large assent cannotMeet many tooMany ok =>
    tooMany w.us
      (many w.us (one_large_government w reach inTheWay expands large)
        (assent w.us (free w.us ok)
          (cannotMeet w.us (one_large_government w reach inTheWay expands large))))
      (act w.us ok)

theorem by_diversity : ByDiversity :=
  fun w act reach inTheWay expands large diverse paralyses ok =>
    paralyses w.us (diverse w.us (one_large_government w reach inTheWay expands large))
      (act w.us ok)

theorem by_enforcement : ByEnforcement :=
  fun w free act reach inTheWay expands large armyOr armyEnds support confidence strangers ok =>
    match armyOr w.us (act w.us ok) with
    | .inl army => armyEnds w.us army (free w.us ok)
    | .inr citizens =>
        strangers w.us (one_large_government w reach inTheWay expands large)
          (confidence w.us (support w.us citizens))

theorem by_accountability : ByAccountability :=
  fun w noAbuse reach inTheWay expands large escapes abused ok =>
    noAbuse w.us ok
      (abused w.us (escapes w.us (one_large_government w reach inTheWay expands large)))

#premises by_representation
#premises by_diversity
#premises by_enforcement
#premises by_accountability

/-! ## Weighing the four reasons

How firmly each premise is held, as a range from a reader on Madison's side (low) to one on
Brutus's side (high). These are illustrative judgments, not established facts; the point is what
the structure does with them. The values and the plainly true facts (a continent can't meet in
person) are certain on both sides. -/

#weigh by_representation, by_diversity, by_enforcement, by_accountability with [
  MustBeFree := certain, MustAct := certain, NoAbuse := certain,
  PowersReachEverything := likely .. veryLikely,
  StatesInTheWay := likely .. veryLikely,
  PowerExpands := tossUp .. likely,
  OneGovernmentIsLarge := veryLikely .. certain,
  AssentThroughKnowingReps := tossUp .. veryLikely,
  LargeCannotMeet := certain,
  KnowingRepsAreMany := likely .. veryLikely,
  TooManyCannotAct := likely .. veryLikely,
  LargeIsDiverse := veryLikely,
  DiversityParalyses := doubtful .. tossUp,
  ArmyOrCitizens := tossUp .. likely,
  ArmyEndsFreedom := likely .. veryLikely,
  SupportNeedsConfidence := likely,
  ConfidenceNeedsKnowing := tossUp .. likely,
  DistanceMakesStrangers := likely .. veryLikely,
  DistanceEscapesControl := tossUp .. likely,
  UnanswerablePowerAbused := likely .. veryLikely]

/-! ## The record -/

@[argument] def record : Argument where
  title := "One free government can't cover a large country"
  area := `Areas.government
  source := some {
    author := "Brutus"
    title := "Brutus No. 1"
    date := "18 October 1787"
    url := "https://teachingamericanhistory.org/document/brutus-i/" }
  question := "Would the Constitution leave the people free?"
  says := "It would merge the states into one government, and one free government can't work over a country this large. There are four separate reasons, each enough alone."
  steps := [
    { verdict := .follows, by_ := ``one_large_government,
      says := "The federal powers are broad and the states are in the way, so the states get swallowed." },
    { verdict := .follows, by_ := ``by_representation,
      says := "Enough representatives to know the people's minds would be too many to act." },
    { verdict := .follows, by_ := ``by_diversity,
      says := "People that different can't agree on laws." },
    { verdict := .follows, by_ := ``by_enforcement,
      says := "People won't trust rulers they don't know, so the laws would need an army." },
    { verdict := .follows, by_ := ``by_accountability,
      says := "Distant officers escape the people's control." }]
  opponent := "Representatives needn't mirror the people. They can refine what the people want (Madison)."
  endings := [
    .fact "Is power always used to grow?",
    .meaning "Does assenting to the laws take representatives who know your mind?"]
  adds := [`Phrases.TooLargeToMeet]

end Brutus

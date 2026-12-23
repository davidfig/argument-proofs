import Arguments.Areas.Power.Phrases

/-! Being told something: when is it a reason to believe it?

What someone said once can't show whether to believe them. So this asks what they would say in every
way things might be, the way a `Situation`'s rule covers every way people might want things. -/

/-- What someone does when the question comes up. -/
inductive Answer where
  | saysSo | deniesIt | saysNothing
  deriving DecidableEq

/-- They say so or deny it, and never keep quiet. -/
def yesOrNo (b : Bool) : Answer := if b then .saysSo else .deniesIt

/-- You hear people on whether something is so. There are `ways` things might be, all equally likely as
far as you know. -/
structure Hearing (people ways : Nat) where
  /-- In which of them the thing is so. -/
  isSo : Fin ways → Bool
  /-- What each person would answer, in each. -/
  says : Fin people → Fin ways → Answer
  /-- What you'd already heard from each. `none` is someone you know nothing from, which isn't the same as
  knowing they said nothing. -/
  before : Fin people → Option Answer := fun _ => none
  /-- What you hear now. -/
  now : Fin people → Option Answer
  /-- How things in fact are. -/
  actual : Fin ways
  /-- What you take it each person would answer. Unless given, you're right about them. -/
  seems : Fin people → Fin ways → Answer := says

namespace Phrases
variable {people ways : Nat}

/-- What you heard is what they'd have answered, if this is how things are. -/
def fits (says : Fin people → Fin ways → Answer) (heard : Fin people → Option Answer) (w : Fin ways) : Bool :=
  (List.finRange people).all fun p => match heard p with | none => true | some a => says p w == a

/-- In how many ways it's so (or isn't) and everything fits, before what you hear now. -/
def fitBefore (h : Hearing people ways) (says : Fin people → Fin ways → Answer) (so : Bool) : Nat :=
  count fun w => h.isSo w == so && fits says h.before w

/-- In how many ways it's so (or isn't) and everything fits, what you hear now included. -/
def fitAfter (h : Hearing people ways) (says : Fin people → Fin ways → Answer) (so : Bool) : Nat :=
  count fun w => h.isSo w == so && (fits says h.before w && fits says h.now w)

/-- What you hear now raises the odds that it's so, going by this account of what each would answer. -/
def raisesTheOdds (h : Hearing people ways) (says : Fin people → Fin ways → Answer) : Prop :=
  fitAfter h says false * fitBefore h says true < fitAfter h says true * fitBefore h says false

/-- It's more likely to be so, given what they really would have said, than it was before you heard them. -/
@[phrase "reason to believe"]
def MoreLikelyThanBefore (h : Hearing people ways) : Prop := raisesTheOdds h h.says

/-- As far as you can tell, it's more likely to be so than it was before you heard them. -/
@[phrase "reason to believe"]
def SeemsMoreLikelyThanBefore (h : Hearing people ways) : Prop := raisesTheOdds h h.seems

/-- What was asked about is so, this time. -/
@[phrase "reliable"]
def RightThisTime (h : Hearing people ways) : Prop := h.isSo h.actual = true

/-- Each person you hear now would answer rightly in more than half of the ways things might be. -/
@[phrase "reliable"]
def UsuallyRight (h : Hearing people ways) : Prop :=
  ∀ p, (h.now p).isSome = true → ways < 2 * count fun w => h.says p w == yesOrNo (h.isSo w)

/-- Nobody you hear now would ever say it's so when it isn't. -/
@[phrase "reliable"]
def NeverSaysItFalsely (h : Hearing people ways) : Prop :=
  ∀ p, (h.now p).isSome = true → ∀ w, h.isSo w = false → h.says p w ≠ .saysSo

/-- What you hear now wasn't bound to happen, given what you'd already heard. It's a low bar: people who
agreed on a story beforehand can pass it. -/
@[phrase "news"]
def MightNotHaveHeardIt (h : Hearing people ways) : Prop :=
  ∃ w, fits h.says h.before w = true ∧ fits h.says h.now w = false

/-- Nothing links them but the truth: once you know whether it's so, what you'd already heard makes what
you hear now no likelier and no less likely. -/
@[phrase "independent"]
def OnlyTheTruthLinksThem (h : Hearing people ways) : Prop := ∀ so : Bool,
  fitAfter h h.says so * (count fun w => h.isSo w == so) =
    fitBefore h h.says so * (count fun w => h.isSo w == so && fits h.says h.now w)

end Phrases

/-! ## Cases -/

namespace Cases

/-- A stopped clock says three, and it is three. CLEAR: that's no reason to believe it's three. -/
@[clear_case] def stoppedClock : Hearing 1 12 where
  isSo w := w == 0
  says _ _ := .saysSo
  now _ := some .saysSo
  actual := 0

/-- A test that finds nobody ill, whoever takes it. It's right 19 times in 20, because the illness is
rare. CLEAR: its all-clear is no reason to believe you're well. -/
@[clear_case] def alwaysSaysYoureWell : Hearing 1 20 where
  isSo w := w != 0
  says _ _ := .saysSo
  now _ := some .saysSo
  actual := 1

/-- A witness who gets it right four times in five. CLEAR: a reason to believe it. -/
@[clear_case] def fallibleWitness : Hearing 1 10 where
  isSo w := w.val < 5
  says _ w := yesOrNo ((w.val % 5 == 4) != decide (w.val < 5))
  now _ := some .saysSo
  actual := 0

/-- Someone known to say the opposite of what's so. CLEAR: their word is no reason to believe it. -/
@[clear_case] def knownLiar : Hearing 1 2 where
  isSo w := w == 0
  says _ w := yesOrNo (w != 0)
  now _ := some .saysSo
  actual := 1

/-- The fallible witness told you, and now nine people tell you too, who'd have repeated whatever the
witness said, true or not. CLEAR: that's no more reason than the witness gave you. -/
@[clear_case] def nineRepeatIt : Hearing 10 10 where
  isSo w := w.val < 5
  says _ w := yesOrNo ((w.val % 5 == 4) != decide (w.val < 5))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- Someone heard it only from the witness, and passes on what the witness says unless it strikes them as
false, which half of the witness's mistakes do. CLEAR: a little more reason, though they saw nothing. -/
@[clear_case] def carefulRepeater : Hearing 2 20 where
  isSo w := w.val < 10
  says p w := if w.val < 8 || w.val == 10 then .saysSo else if p = 0 then yesOrNo (w.val == 11) else .saysNothing
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- A witness who's right two times in three told you, and now a second does, just as good, who saw it
for themselves, and nothing that would mislead one would mislead the other. CLEAR: more reason than one gave you. -/
@[clear_case] def secondWitness : Hearing 2 18 where
  isSo w := w.val < 9
  says p w := yesOrNo (((if p = 0 then w.val % 3 else w.val / 3 % 3) == 2) != decide (w.val < 9))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- Two students of the same teacher, each right two times in three. Some of their mistakes are their own, and
some they learned together. Among those they share are saying it's so when it isn't. The first told you, and now the second
does. CLEAR: more reason than the first alone gave you. -/
@[clear_case] def sameTeacher : Hearing 2 18 where
  isSo w := w.val < 9
  says p w := yesOrNo ((if p = 0 then w.val % 9 < 3 else [0, 1, 5].contains (w.val % 9)) != decide (w.val < 9))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 3

/-- Two radiologists, each right two times in three, who were taught to miss the same faint tumors. They don't
see tumors that aren't there in the same places. The first saw one, and now the second does. CLEAR: more reason
than the first alone gave you. -/
@[clear_case] def sharedBlindSpot : Hearing 2 18 where
  isSo w := w.val < 9
  says p w := yesOrNo ((if p = 0 then w.val % 9 < 3 else [0, 1, 2, 9, 12, 13].contains w.val) != decide (w.val < 9))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 3

/-- A doctor may be good (right three times in four) or no better than guessing, and you can't tell which. A
friend who can tell repeats what this one says if the doctor is good, and otherwise says nothing, and you know
that about your friend. The doctor told you, and now your friend says it too. CLEAR: more reason than the doctor
alone gave you. The friend has no opinion of their own about the illness, and does know something you don't:
whether this doctor is good. -/
@[clear_case] def followerWhoChoosesWell : Hearing 2 16 where
  isSo w := w.val < 8
  says p w := if p = 0 || w.val % 8 < 4 then yesOrNo ([0, 4, 5].contains (w.val % 8) != decide (w.val < 8))
    else .saysNothing
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 1

/-- One witness says it's so and two just as good, who saw it for themselves, deny it. CLEAR: no reason to
believe it, though someone told you so. -/
@[clear_case] def oneAgainstTwo : Hearing 3 54 where
  isSo w := w.val < 27
  says p w := yesOrNo (((if p = 0 then w.val % 3 else if p = 1 then w.val / 3 % 3 else w.val / 9 % 3) == 2) !=
    decide (w.val < 27))
  now p := some (if p = 0 then .saysSo else .deniesIt)
  actual := 29

/-- A test says you have a rare illness. One person in twenty has it. The test always finds it, and also
says so of three people who are well. CLEAR: a reason to think you have it, and not enough to believe
you do, since three in four who hear this are well. -/
@[clear_case] def rareIllnessTest : Hearing 1 20 where
  isSo w := w == 0
  says _ w := yesOrNo (w.val < 4)
  now _ := some .saysSo
  actual := 1

/-- Nobody could make them say anything, and they'd say they were content whether they were or not. CLEAR:
their saying it is no reason to believe it. -/
@[clear_case] def freeButProud : Hearing 1 2 where
  isSo w := w == 0
  says _ _ := .saysSo
  now _ := some .saysSo
  actual := 0

/-- A thermometer that works. For all you know, it's stuck. OPEN: is its reading a reason? -/
@[open_case] def untriedThermometer : Hearing 1 2 where
  isSo w := w == 0
  says _ w := yesOrNo (w == 0)
  now _ := some .saysSo
  actual := 0
  seems _ _ := .saysSo

/-- A second witness who seems to have seen it for themselves, and in fact just copied the first. You've no
way to tell. OPEN: do they give you more reason? -/
@[open_case] def hiddenCopy : Hearing 2 18 where
  isSo w := w.val < 9
  says _ w := yesOrNo ((w.val % 3 == 2) != decide (w.val < 9))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0
  seems p w := yesOrNo (((if p = 0 then w.val % 3 else w.val / 3 % 3) == 2) != decide (w.val < 9))

end Cases

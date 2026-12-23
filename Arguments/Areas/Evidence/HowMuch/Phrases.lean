import Arguments.Areas.Evidence.Weight.Phrases

/-! How much of a reason something is.

"It counts for more" hides two ideas. One is how strongly what you hear points to the claim: what it multiplies
the odds by. The other is how far it moves you: how much likelier the claim is afterwards than it was before.
The same strength moves you a long way from a coin flip, and hardly at all when you're nearly sure already or when
the claim is a very long shot. `Weight/` measures strength. This adds movement, and asks how strong is strong enough to
matter. -/

namespace Phrases
variable {people ways : Nat}

/-- What you hear now multiplies the odds by more than `percent` in a hundred, going by this account of what each
would answer. At 100 this is `raisesTheOdds`: any gain at all. -/
def strongerThan (percent : Nat) (h : Hearing people ways) (says : Fin people → Fin ways → Answer) : Prop :=
  percent * (fitAfter h says false * fitBefore h says true) < 100 * (fitAfter h says true * fitBefore h says false)

/-- What you hear now multiplies the odds by more than `percent` in a hundred, given what they really would have
said. -/
@[phrase "strong evidence"]
def MultipliesTheOddsByMoreThan (percent : Nat) (h : Hearing people ways) : Prop := strongerThan percent h h.says

/-- How far you move when the ways it's so and isn't go from `so` and `not` to `so'` and `not'`: how much likelier
it gets, out of all the ways left. Kept as a top and a bottom so nothing is divided. -/
def movement (so not so' not' : Nat) : Int × Int :=
  ((so' : Int) * not - (so : Int) * not', ((so : Int) + not) * (so' + not'))

/-- How far what you hear now moves you, given what you'd already heard. -/
def movesGiven (h : Hearing people ways) : Int × Int :=
  movement (fitBefore h h.says true) (fitBefore h h.says false) (fitAfter h h.says true) (fitAfter h h.says false)

/-- How far it would move you if it were all you'd heard. -/
def movesAlone (h : Hearing people ways) : Int × Int :=
  movement (ways' h true) (ways' h false) (fitNow h true) (fitNow h false)

/-- What you hear now moves you further, up or down, than it would if it were all you'd heard. This is about how
far you move, and not how strong it is: `AddsMoreThanAlone` is about that. -/
@[phrase "counts for more"]
def MovesYouMoreThanAlone (h : Hearing people ways) : Prop :=
  ((movesAlone h).1.natAbs : Int) * (movesGiven h).2 < ((movesGiven h).1.natAbs : Int) * (movesAlone h).2

/-- What you hear now moves you less far, up or down, than it would if it were all you'd heard. -/
@[phrase "counts for less"]
def MovesYouLessThanAlone (h : Hearing people ways) : Prop :=
  ((movesGiven h).1.natAbs : Int) * (movesAlone h).2 < ((movesAlone h).1.natAbs : Int) * (movesGiven h).2

/-! ## When does a second voice move you more? -/

/-- What decides it. `n`, `b`, `m` and `a` count the ways at the start, after the first voice, after the second
alone, and after both, where it's so and where it isn't. -/
theorem movement_difference (nT nF bT bF mT mF aT aF : Int) (t : aT * nT = bT * mT) (f : aF * nF = bF * mF) :
    ((aT * bF - bT * aF) * ((nT + nF) * (mT + mF)) - (mT * nF - nT * mF) * ((bT + bF) * (aT + aF))) * (nT * nF) =
      (mT * nF - nT * mF) * (bT * nF - nT * bF) * (nF * aF - nT * aT) := by grind

theorem same_sign {x n k z : Int} (hn : 0 < n) (hk : 0 < k) (e : x * n = k * z) : 0 < x ↔ 0 < z := by
  constructor
  · intro hx
    have pos := Int.mul_pos hx hn
    refine Int.not_le.mp fun hz => ?_
    have := Int.mul_le_mul_of_nonneg_left hz (Int.le_of_lt hk)
    omega
  · intro hz
    have pos := Int.mul_pos hk hz
    refine Int.not_le.mp fun hx => ?_
    have := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hn)
    omega

/-- What the two results below share: the difference in movement has the sign of the odds against at the start and
the end, less the odds for. -/
theorem movement_signs (h : Hearing people ways) (ind : OnlyTheTruthLinksThem h)
    (first : ways' h true * fitBefore h h.says false < fitBefore h h.says true * ways' h false)
    (second : ways' h true * fitNow h false < fitNow h true * ways' h false) :
    ((movesGiven h).1.natAbs : Int) = (movesGiven h).1 ∧ ((movesAlone h).1.natAbs : Int) = (movesAlone h).1 ∧
    ∃ n k : Int, 0 < n ∧ 0 < k ∧
      ((movesGiven h).1 * (movesAlone h).2 - (movesAlone h).1 * (movesGiven h).2) * n =
        k * ((ways' h false : Int) * fitAfter h h.says false - ways' h true * fitAfter h h.says true) := by
  have t := congrArg (Nat.cast (R := Int)) (ind true)
  have f := congrArg (Nat.cast (R := Int)) (ind false)
  have some : fitNow h true ≤ ways' h true := by
    unfold fitNow ways' count
    exact List.countP_mono_left fun w _ e => by simp only [Bool.and_eq_true] at e; exact e.1
  have t : (fitAfter h h.says true : Int) * ways' h true = fitBefore h h.says true * fitNow h true := by
    simpa [ways', fitNow] using t
  have f : (fitAfter h h.says false : Int) * ways' h false = fitBefore h h.says false * fitNow h false := by
    simpa [ways', fitNow] using f
  unfold movesGiven movesAlone movement
  generalize fitAfter h h.says true = aT at *
  generalize fitAfter h h.says false = aF at *
  generalize fitBefore h h.says true = bT at *
  generalize fitBefore h h.says false = bF at *
  generalize fitNow h true = mT at *
  generalize fitNow h false = mF at *
  generalize ways' h true = nT at *
  generalize ways' h false = nF at *
  have hnF : 0 < nF := Nat.pos_of_ne_zero fun e => by subst e; simp at second
  have hmT : 0 < mT := Nat.pos_of_ne_zero fun e => by subst e; simp at second
  have hnT : 0 < nT := Nat.lt_of_lt_of_le hmT some
  have first : (0 : Int) < bT * nF - nT * bF := by have := Int.ofNat_lt.mpr first; push_cast at this; omega
  have second : (0 : Int) < mT * nF - nT * mF := by have := Int.ofNat_lt.mpr second; push_cast at this; omega
  have n : (0 : Int) < nT * nF := Int.mul_pos (Int.ofNat_lt.mpr hnT) (Int.ofNat_lt.mpr hnF)
  have up : (0 : Int) ≤ aT * bF - bT * aF := by
    refine Int.not_lt.mp fun down => ?_
    have e : ((aT : Int) * bF - bT * aF) * (nT * nF) = (bT * bF) * (mT * nF - nT * mF) := by grind
    have := Int.mul_lt_mul_of_pos_right down n
    have : (0 : Int) ≤ (bT * bF) * (mT * nF - nT * mF) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.le_of_lt second)
    omega
  exact ⟨Int.natAbs_of_nonneg up, Int.natAbs_of_nonneg (Int.le_of_lt second), nT * nF,
    (mT * nF - nT * mF) * (bT * nF - nT * bF), n, Int.mul_pos second first,
    movement_difference nT nF bT bF mT mF aT aF t f⟩

/-- Take two voices that nothing links but the truth, each a reason to believe it. The second moves you more than
it would alone exactly when the odds you started with, times the odds you end with, come to less than even. So it
turns on where you start and how strong the voices are, and not on what sort of voices they are. -/
theorem moves_you_more_iff (h : Hearing people ways) (ind : OnlyTheTruthLinksThem h)
    (first : ways' h true * fitBefore h h.says false < fitBefore h h.says true * ways' h false)
    (second : ways' h true * fitNow h false < fitNow h true * ways' h false) :
    MovesYouMoreThanAlone h ↔ ways' h true * fitAfter h h.says true < ways' h false * fitAfter h h.says false := by
  obtain ⟨g, a, n, k, hn, hk, e⟩ := movement_signs h ind first second
  have := same_sign hn hk e
  unfold MovesYouMoreThanAlone
  rw [g, a, ← Int.ofNat_lt]; push_cast; omega

/-- And it moves you less exactly when they come to more than even. -/
theorem moves_you_less_iff (h : Hearing people ways) (ind : OnlyTheTruthLinksThem h)
    (first : ways' h true * fitBefore h h.says false < fitBefore h h.says true * ways' h false)
    (second : ways' h true * fitNow h false < fitNow h true * ways' h false) :
    MovesYouLessThanAlone h ↔ ways' h false * fitAfter h h.says false < ways' h true * fitAfter h h.says true := by
  obtain ⟨g, a, n, k, hn, hk, e⟩ := movement_signs h ind first second
  have := same_sign (x := -((movesGiven h).1 * (movesAlone h).2 - (movesAlone h).1 * (movesGiven h).2))
    (z := -((ways' h false : Int) * fitAfter h h.says false - ways' h true * fitAfter h h.says true)) hn hk
    (by rw [Int.neg_mul, Int.mul_neg, e])
  unfold MovesYouLessThanAlone
  rw [g, a, ← Int.ofNat_lt]; push_cast; omega

/-- For two equally strong voices it comes to this: the second moves you more than it would alone exactly when the
first left you thinking it more likely false than true. -/
theorem equally_strong_moves_you_more_iff (h : Hearing people ways) (ind : OnlyTheTruthLinksThem h)
    (doubt : StillInDoubt h) (first : ways' h true * fitBefore h h.says false < fitBefore h h.says true * ways' h false)
    (same : fitNow h true * fitBefore h h.says false = fitBefore h h.says true * fitNow h false)
    (second : ways' h true * fitNow h false < fitNow h true * ways' h false) :
    MovesYouMoreThanAlone h ↔ fitBefore h h.says true < fitBefore h h.says false := by
  rw [moves_you_more_iff h ind first second]
  have t : fitAfter h h.says true * ways' h true = fitBefore h h.says true * fitNow h true := ind true
  have f : fitAfter h h.says false * ways' h false = fitBefore h h.says false * fitNow h false := ind false
  rw [Nat.mul_comm (ways' h true), Nat.mul_comm (ways' h false), t, f]
  have hbF := doubt.2
  have hmF : 0 < fitNow h false := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.mul_zero] at same
    rcases Nat.mul_eq_zero.mp same with z | z
    · rw [z] at second; simp at second
    · omega
  generalize fitBefore h h.says true = bT at *
  generalize fitBefore h h.says false = bF at *
  generalize fitNow h true = mT at *
  generalize fitNow h false = mF at *
  have same : (mT : Int) * bF = bT * mF := by exact_mod_cast same
  have := same_sign (x := (bF : Int) * mF - bT * mT) (n := bF) (k := mF * (bF + bT)) (z := bF - bT)
    (Int.ofNat_lt.mpr hbF) (Int.mul_pos (Int.ofNat_lt.mpr hmF) (by omega)) (by grind)
  rw [← Int.ofNat_lt]; push_cast; omega

end Phrases

/-! ## Cases -/

namespace Cases

/-- A car has one of 17 number plates, all equally likely. A drunk witness names one. He's right half the time, and
otherwise names one of the other 16 at random. Then a teenager known for making things up, who can't have heard
him, names the same one. The teenager tells the truth one time in five, and otherwise does the same. CLEAR: a good
reason to believe it's that plate. Whether it's a better one than the teenager would have been alone is what
`StrengthOrMovement` takes apart. -/
@[clear_case] def matchingPlate : Hearing 2 680 where
  isSo w := w.val < 40
  says p w := yesOrNo (if w.val < 40 then (if p = 0 then w.val % 2 == 0 else w.val / 2 % 5 == 0)
    else (if p = 0 then (w.val - 40) % 32 == 0 else (w.val - 40) / 32 == 0))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- A blood test says you're low in iron, and a fresh sample at another laboratory, which isn't told, says so too.
One person in five is low in iron. Each test finds it four times in five, and says so of one in ten who aren't.
CLEAR: the second is as good a test as the first. Ruled by David, 2026-12-23. -/
@[clear_case] def twoLaboratories : Hearing 2 125 where
  isSo w := w.val < 25
  says p w := yesOrNo (if w.val < 25 then (if p = 0 then w.val % 5 < 4 else w.val / 5 < 4)
    else (if p = 0 then (w.val - 25) % 10 == 0 else (w.val - 25) / 10 == 0))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- A chatbot gives an answer that's as likely right as wrong. You ask if it's sure, and it says yes, as it would
19 times in 20 if it were right and 18 times in 20 if it were wrong. CLEAR: its saying so is no reason worth
mentioning. -/
@[clear_case] def sureOfItself : Hearing 2 40 where
  isSo w := w.val < 20
  says p w := if p = 0 then .saysSo else if w.val < 20 then yesOrNo (w.val < 19) else yesOrNo (w.val < 38)
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

/-- The same two laboratories, for something only one person in 25 has. CLEAR: the second is as good a test as it
was before. Only how common the condition is has changed. -/
@[clear_case] def twoLaboratoriesRare : Hearing 2 625 where
  isSo w := w.val < 25
  says p w := yesOrNo (if w.val < 25 then (if p = 0 then w.val % 5 < 4 else w.val / 5 < 4)
    else (if p = 0 then (w.val - 25) % 10 == 0 else (w.val - 25) / 10 % 10 == 0))
  before p := if p = 0 then some .saysSo else none
  now p := if p = 0 then none else some .saysSo
  actual := 0

end Cases

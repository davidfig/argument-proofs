import Arguments.Areas.Evidence.Reason.Phrases

/-! How much what you hear now adds, compared with what it would add if it were all you'd heard.

Odds are compared as fractions, kept as a top and a bottom so nothing is divided. -/

namespace Phrases
variable {people ways : Nat}

/-- How many ways it's so, or isn't. -/
def ways' (h : Hearing people ways) (so : Bool) : Nat := count fun w => h.isSo w == so

/-- How many ways it's so, or isn't, and they'd say what you hear now. -/
def fitNow (h : Hearing people ways) (so : Bool) : Nat :=
  count fun w => h.isSo w == so && fits h.says h.now w

/-- What you hear now multiplies the odds by `top / bottom`, given what you'd already heard. -/
def weightGiven (h : Hearing people ways) : Nat × Nat :=
  (fitAfter h h.says true * fitBefore h h.says false, fitBefore h h.says true * fitAfter h h.says false)

/-- What it would multiply them by if it were all you'd heard. -/
def weightAlone (h : Hearing people ways) : Nat × Nat :=
  (fitNow h true * ways' h false, ways' h true * fitNow h false)

/-- After what you'd already heard, it could still be so and could still not be. -/
abbrev StillInDoubt (h : Hearing people ways) : Prop := 0 < fitBefore h h.says true ∧ 0 < fitBefore h h.says false

/-- What you hear now adds as much as it would if it were all you'd heard. If you were already certain, nothing
could add anything, so this is false. -/
@[phrase "counts in full"]
def AddsItsFullWeight (h : Hearing people ways) : Prop := StillInDoubt h ∧
  (weightGiven h).1 * (weightAlone h).2 = (weightGiven h).2 * (weightAlone h).1

/-- What you hear now adds less than it would if it were all you'd heard. -/
@[phrase "counts for less"]
def AddsLessThanAlone (h : Hearing people ways) : Prop :=
  (weightGiven h).1 * (weightAlone h).2 < (weightGiven h).2 * (weightAlone h).1

/-- What you hear now adds more than it would if it were all you'd heard. -/
@[phrase "counts for more"]
def AddsMoreThanAlone (h : Hearing people ways) : Prop :=
  (weightGiven h).2 * (weightAlone h).1 < (weightGiven h).1 * (weightAlone h).2

/-- If nothing links them but the truth, and you weren't already certain, what you hear now adds its full weight:
independent witnesses multiply the odds. -/
theorem independent_adds_its_full_weight (h : Hearing people ways) (doubt : StillInDoubt h)
    (ind : OnlyTheTruthLinksThem h) : AddsItsFullWeight h := by
  refine ⟨doubt, ?_⟩
  have t := ind true
  have f := ind false
  unfold weightGiven weightAlone ways' fitNow
  simp only at t f ⊢
  generalize fitAfter h h.says true = a at t ⊢
  generalize fitAfter h h.says false = c at f ⊢
  generalize fitBefore h h.says true = b at t ⊢
  generalize fitBefore h h.says false = d at f ⊢
  generalize (count fun w => h.isSo w == true) = nT at t ⊢
  generalize (count fun w => h.isSo w == false) = nF at f ⊢
  generalize (count fun w => h.isSo w == true && fits h.says h.now w) = mT at t ⊢
  generalize (count fun w => h.isSo w == false && fits h.says h.now w) = mF at f ⊢
  calc a * d * (nT * mF) = (a * nT) * d * mF := by ac_rfl
    _ = (b * mT) * d * mF := by rw [t]
    _ = b * mT * (d * mF) := by ac_rfl
    _ = b * mT * (c * nF) := by rw [f]
    _ = b * c * (mT * nF) := by ac_rfl

/-! ## Medicine's formula

Two medical tests can go wrong together, and medicine records that twice: once among people who are ill and
once among people who are well. Each is a covariance, how much oftener the two come up together than chance
would have it. (Equations 6 to 8 of Subtil, Oliveira and Pacheco, "The cost of not having a perfect reference in
diagnostic accuracy studies", 2016, https://arxiv.org/abs/1608.06677. None of this is new here. What's shown is
that it agrees with this library's phrases.) -/

/-- How much oftener what you'd heard and what you hear now come together than chance would have it, among the
ways it's so, or isn't. It's medicine's covariance times the square of the number of ways, so it stays a whole
number. -/
def beyondChance (h : Hearing people ways) (so : Bool) : Int :=
  (fitAfter h h.says so : Int) * ways' h so - (fitBefore h h.says so : Int) * fitNow h so

/-- "Nothing links them but the truth" is medicine's conditional independence: both covariances are zero. -/
theorem independent_iff_none_beyond_chance (h : Hearing people ways) :
    OnlyTheTruthLinksThem h ↔ ∀ so, beyondChance h so = 0 := by
  unfold OnlyTheTruthLinksThem beyondChance ways' fitNow
  constructor
  · intro i so
    have := congrArg (Nat.cast (R := Int)) (i so)
    push_cast at this; omega
  · intro z so
    have := z so
    have e : ((fitAfter h h.says so * (count fun w => h.isSo w == so) : Nat) : Int) =
        ((fitBefore h h.says so * (count fun w => h.isSo w == so && fits h.says h.now w) : Nat) : Int) := by
      push_cast; omega
    exact Int.ofNat.inj e

/-- The two weights differ by what's beyond chance on each side. -/
theorem weights_differ_by (h : Hearing people ways) :
    (((weightGiven h).1 * (weightAlone h).2 : Nat) : Int) - ((weightGiven h).2 * (weightAlone h).1 : Nat) =
      beyondChance h true * (fitBefore h h.says false * fitNow h false) -
        beyondChance h false * (fitBefore h h.says true * fitNow h true) := by
  unfold beyondChance weightGiven weightAlone
  push_cast
  grind

/-- Exactly when a second voice counts for less than it would alone: when their coming together beyond chance is
greater, for its size, where it isn't so than where it is. -/
theorem counts_for_less_iff (h : Hearing people ways) : AddsLessThanAlone h ↔
    beyondChance h true * (fitBefore h h.says false * fitNow h false) <
      beyondChance h false * (fitBefore h h.says true * fitNow h true) := by
  have := weights_differ_by h
  unfold AddsLessThanAlone; omega

/-- And exactly when it counts for more. -/
theorem counts_for_more_iff (h : Hearing people ways) : AddsMoreThanAlone h ↔
    beyondChance h false * (fitBefore h h.says true * fitNow h true) <
      beyondChance h true * (fitBefore h h.says false * fitNow h false) := by
  have := weights_differ_by h
  unfold AddsMoreThanAlone; omega

end Phrases

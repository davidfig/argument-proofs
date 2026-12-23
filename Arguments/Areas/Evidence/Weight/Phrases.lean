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

/-- What you hear now adds as much as it would if it were all you'd heard. -/
@[phrase "counts in full"]
def AddsItsFullWeight (h : Hearing people ways) : Prop :=
  (weightGiven h).1 * (weightAlone h).2 = (weightGiven h).2 * (weightAlone h).1

/-- What you hear now adds less than it would if it were all you'd heard. -/
@[phrase "counts for less"]
def AddsLessThanAlone (h : Hearing people ways) : Prop :=
  (weightGiven h).1 * (weightAlone h).2 < (weightGiven h).2 * (weightAlone h).1

/-- What you hear now adds more than it would if it were all you'd heard. -/
@[phrase "counts for more"]
def AddsMoreThanAlone (h : Hearing people ways) : Prop :=
  (weightGiven h).2 * (weightAlone h).1 < (weightGiven h).1 * (weightAlone h).2

/-- If nothing links them but the truth, what you hear now adds its full weight: independent witnesses
multiply the odds. -/
theorem independent_adds_its_full_weight (h : Hearing people ways) (ind : OnlyTheTruthLinksThem h) :
    AddsItsFullWeight h := by
  have t := ind true
  have f := ind false
  unfold AddsItsFullWeight weightGiven weightAlone ways' fitNow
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

end Phrases

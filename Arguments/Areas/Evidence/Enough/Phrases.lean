import Arguments.Areas.Evidence.Reason.Phrases

/-! Enough reason to believe something, and not merely more than you had. -/

namespace Phrases
variable {people ways : Nat}

/-- After hearing them, it's more likely so than not. -/
@[phrase "reason to believe"]
def MoreLikelyThanNot (h : Hearing people ways) : Prop := fitAfter h h.says false < fitAfter h h.says true

/-- After hearing them, it's more than `t` times likelier to be so than not. -/
@[phrase "reason to believe"]
def TimesLikelierThanNot (t : Nat) (h : Hearing people ways) : Prop :=
  t * fitAfter h h.says false < fitAfter h h.says true

end Phrases

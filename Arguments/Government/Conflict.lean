import Arguments.Core.Tools
import Arguments.Core.Record

/-! Premises that can't all be true: the smallest example of losing a value argument by
contradicting yourself. -/

namespace Conflict

/-- Nobody can hold all four of these. Giving up any one of them is enough, and Lean doesn't
say which. -/
theorem cannot_hold_all_four (Act : Type) (allowed violatesRights takesProperty : Act → Prop)
    (cancelDebts : Act)
    (rights_always_win : ∀ a, violatesRights a → ¬ allowed a)
    (property_is_a_right : ∀ a, takesProperty a → violatesRights a)
    (cancelling_takes_property : takesProperty cancelDebts)
    (majority_may_cancel : allowed cancelDebts) : False :=
  rights_always_win _ (property_is_a_right _ cancelling_takes_property) majority_may_cancel

/-! ## The record -/

@[argument] def record : Argument where
  title := "Four things nobody can hold together"
  area := `Areas.government
  partOf := some `Federalist10.StressTests.record
  question := "May a majority cancel debts?"
  says := "Rights always win, property is a right, cancelling debts takes property, and a majority may cancel debts. One of them has to go."
  steps := [
    { verdict := .fails, by_ := ``cannot_hold_all_four,
      says := "All four together are a contradiction. Which to give up isn't something logic can say." }]
  opponent := "Property is a right, but not one that always wins."
  endings := [
    .value "Which of the four would you give up?"]

end Conflict

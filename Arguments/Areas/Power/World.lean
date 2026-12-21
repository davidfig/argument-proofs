import Arguments.Areas.Power.Phrases

/-! The world that claims about power are made in.

Two proofs in separate files never disagree: Lean lets both stand, even if nobody could hold both.
So arguments state what they hold as claims about the same `World`, tagged `@[claim]`, and
`Ledger.lean` has to show them all true together. That's what lets a new argument break an old one. -/

/-- What's in dispute: who has something to object to, and what about. -/
structure Power.World where
  /-- This person can object to the *power* others have over their own affairs or their wants.
  `price` is the most anyone else can make them pay for doing what they want in their own affairs.

  This used to be `complaint`, which was a word and not a phrase. It also seemed to cover not being
  counted as an equal, which nothing here models, so claims about power were quietly answering that
  too (`Schools/AddingNotTaking.lean`). -/
  complaintAboutPower : {n : Nat} → {I : Type} → Phrases.Life n I → (price : Nat) → Prop
  /-- The most that others may make someone pay before it counts. -/
  bearable : Nat

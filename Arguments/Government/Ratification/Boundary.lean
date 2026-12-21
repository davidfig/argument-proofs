import Arguments.Core.Tools
import Arguments.Core.Record

/-! Montesquieu's dilemma, the confederate escape, and who guards the boundary.

* Montesquieu, Spirit of the Laws VIII.16: "It is natural for a republic to have only a small
  territory". IX.1 adds a dilemma: a small republic "is destroyed by a foreign force", and a large one
  "is ruined by an internal imperfection". The way out is the confederate republic, which has "all
  the internal advantages of a republican, together with the external force of a monarchical,
  government".
* Brutus I uses VIII.16. Hamilton (Fed 9) uses IX.1. Each side quotes the half that helps it.
* Madison (Fed 39) sorts the plan on five dimensions. Foundation is federal, sources mixed,
  operation national, extent federal, amendment mixed: "a composition of both".
* Fed 39 concedes that boundary disputes go to a tribunal "established under the general
  government". Brutus XI: that court "will lean strongly in favour of the general government". -/

namespace Boundary

/-- Montesquieu's dilemma: being small internally and large externally is the only way through.
Hypothesis style. -/
theorem only_the_confederate_escape {R : Type} (SmallInside BigOutside Survives : R → Prop)
    (foreign : ∀ r, ¬ BigOutside r → ¬ Survives r)     -- FACT (IX.1): small falls to invaders
    (internal : ∀ r, ¬ SmallInside r → ¬ Survives r)    -- FACT (VIII.16, IX.1): large decays
    : ∀ r, Survives r → SmallInside r ∧ BigOutside r := by
  intro r h
  exact ⟨Classical.byContradiction fun hs => internal r hs h,
         Classical.byContradiction fun hb => foreign r hb h⟩

/-! What makes a confederacy "small inside"? Montesquieu's IX.1 mechanism, as Hamilton quotes it
in Fed 9: a usurper can't win credit in every member; "the others are able to quell" an
insurrection; abuses "are reformed by those that remain sound". Every part of that mechanism
needs the **members** to keep their own organization, force and judgment. Of Fed 39's five
dimensions, that is *extent* (residual sovereignty), not *operation*. -/

/-- The five dimensions of Federalist 39. -/
inductive Dim | foundation | sources | operation | extent | amendment
  deriving DecidableEq

inductive Character | federal | national | mixed
  deriving DecidableEq

/-- Madison's verdicts, as Fed 39 gives them. -/
def fed39 : Dim → Character
  | .foundation => .federal
  | .sources => .mixed
  | .operation => .national
  | .extent => .federal
  | .amendment => .mixed

/-- On Fed 39's own verdict, the dimension Montesquieu's mechanism needs comes out federal. -/
theorem extent_is_federal : fed39 .extent = .federal := rfl

/-! So the static answer favours Madison. Brutus's argument is about change over time. A national
*operation* (laws acting on individuals, a necessary-and-proper clause, supremacy) will wear the
federal *extent* away. Who stops it? The tribunal of Fed 39. Formalized: -/

/-- Brutus turns Madison's own Fed 10 ¶8 premise against him. Hypothesis style. -/
theorem boundary_drifts {Court : Type} (court : Court)
    (Interested Biased : Court → Prop) (Drifts : Prop)
    -- VALUE that is also FACT (Fed 10 ¶8): "No man is allowed to be a judge in his own cause;
    -- because his interest would certainly bias his judgment"
    (interest_biases : ∀ c, Interested c → Biased c)
    -- FACT (Fed 39 concession + Brutus XI ¶27): the court belongs to one side of the dispute
    (court_is_party : Interested court)
    -- FACT: a biased final umpire moves the line its own way, with "no appeal" (Brutus XI ¶22)
    (bias_moves_line : Biased court → Drifts) : Drifts :=
  bias_moves_line (interest_biases court court_is_party)

/-! Madison's reply is built into the Constitution: judges hold office during good behaviour with
fixed salaries. Fed 51 ¶2 says permanent tenure "must soon destroy all sense of dependence on the
authority conferring them". So he denies `court_is_party`: a judge whose tenure is permanent has
no stake in the federal government's size. Brutus XI ¶27 answers with a different interest:
"Every body of men invested with office are tenacious of power", and the court's own "dignity and
importance" grows with federal power. The judges are interested in **their own** jurisdiction, not
in Congress's, and the two grow together.

So the atom is a FACT about motive: **does the court's interest in its own power line up with the
general government's power?** Tenure cuts the tie to the appointing branch. It does not cut the
tie to the institution's own jurisdiction. Brutus's English precedent (the Exchequer growing beyond
"the king's debts", XI ¶29) is evidence that institutions grow their own jurisdiction. -/

/-- Necessity check: if the court has no stake (Madison's tenure argument wins), the drift doesn't
follow. -/
theorem no_stake_no_drift : ∃ (Interested Biased : Unit → Prop) (Drifts : Prop),
    (∀ c, Interested c → Biased c) ∧ (Biased () → Drifts) ∧ ¬ Interested () ∧ ¬ Drifts :=
  ⟨fun _ => False, fun _ => False, False, fun _ h => h, fun h => h, fun h => h, fun h => h⟩

/-! An INVENTED repair that neither side proposed: a boundary umpire chosen jointly (half by the
states, half by Congress), or a rule that ties go to the states. Brutus's argument would then lose
`court_is_party`, and Madison's "appeal to the sword" worry (Fed 39) would still be met. The
Senate's role in confirming judges is a weak version of the first. The Tenth Amendment (1791) is a
weak version of the second, a rule of construction rather than an umpire. (The Tenth Amendment is
recalled from memory, not re-checked this session.) -/

/-! ## The record -/

@[argument] def record : Argument where
  title := "Who guards the line between the states and the nation?"
  area := `Areas.government
  partOf := some `Bedrock.record
  source := some {
    author := "Montesquieu, James Madison and Brutus"
    title := "The Spirit of the Laws; Federalist No. 39; Brutus No. 11"
    date := "1748; 1788" }
  question := "If a federal court settles disputes about federal power, will the line hold?"
  says := "Only a union that's small inside and large outside survives. But if the court that guards the line belongs to one side, the line moves."
  steps := [
    { verdict := .follows, by_ := ``only_the_confederate_escape,
      says := "Small countries fall to invaders and large ones decay, so only a confederacy survives." },
    { verdict := .follows, by_ := ``boundary_drifts,
      says := "No one may judge their own case, and the court belongs to the federal side, so the line drifts." },
    { verdict := .fails, by_ := ``no_stake_no_drift,
      says := "If the court has no stake in it, that doesn't follow." }]
  opponent := "Judges who hold office for life owe nothing to whoever appointed them."
  endings := [
    .fact "Does a court's interest in its own power line up with the federal government's?"]

end Boundary

/-! Open questions, each settled by a setting of its own.

An area used to keep one `Knobs` structure with a field for every open question in it, so each new question
meant editing a definition every agent in the area shared, and every proof that built one. Now an open
question is declared where it's needed, as a `Knob`, and a proof that something holds however the open
questions are settled covers every `Settings`, including ones for questions nobody has asked yet. So adding a
question can't break a proof somewhere else. -/

/-- One open question, named after the declaration that asks it. Write `⟨decl_name%⟩`. -/
structure Knob where
  name : Lean.Name

/-- A way of settling every open question there is, or ever will be. A yes-or-no question reads 0 as no. -/
def Settings := Lean.Name → Nat

namespace Settings

/-- Every question answered no, or 0. -/
def none : Settings := fun _ => 0
/-- How this question is answered, if it's yes or no. -/
def yes (s : Settings) (k : Knob) : Bool := s k.name != 0
/-- How this question is answered, if it's a number. -/
def num (s : Settings) (k : Knob) : Nat := s k.name
/-- The same, but with this question answered this way. -/
def set (s : Settings) (k : Knob) (v : Nat) : Settings := fun n => if n == k.name then v else s n

/-- How this question is answered, if it's an amount that nearly everyone would put somewhere from `low` to
`high`. For "how much is too much?" and the like: the clear cases settle both ends, and where the line falls
between them stays open. Answers past `high` count as `high`. -/
def between (s : Settings) (k : Knob) (low high : Nat) : Nat := low + min (s.num k) (high - low)

theorem low_le_between (s : Settings) (k : Knob) (low high : Nat) : low ≤ s.between k low high := Nat.le_add_right _ _

theorem between_le_high (s : Settings) (k : Knob) {low high : Nat} (h : low ≤ high) : s.between k low high ≤ high := by
  unfold between; omega

end Settings

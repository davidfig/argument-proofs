import Arguments.Core.Tools

/-! Shared phrases about votes. -/

namespace Phrases

/-! ## Votes on measures

`Government/Brutus/Cruxes.lean` and `Government/Ratification/Logrolling.lean` both used to call this `passes`, and meant
different things by it. -/

/-- What a measure does to each voter or group: positive helps, negative costs. -/
abbrev Measure := List Int

/-- More than half aren't hurt by it, so anyone it doesn't touch counts as letting it through. -/
@[phrase "majority"]
def MostArentHurt (m : Measure) : Bool := 2 * (m.filter fun e => decide (0 ≤ e)).length > m.length

/-- More than half gain from it, so anyone it doesn't touch counts against it. -/
@[phrase "majority"]
def MostGain (m : Measure) : Bool := 2 * (m.filter fun e => decide (0 < e)).length > m.length

/-- The total gain to everyone, a stand-in for the public good. -/
def net (m : Measure) : Int := m.foldl (· + ·) 0

/-- The two come apart exactly where it matters: a measure that ruins one group and touches nobody
else. So "many groups don't protect a lone minority" (`Cruxes.persecution_passes`) is true of one
phrase and false of the other. It depends on whether bystanders wave things through. -/
theorem bystanders_decide_persecution :
    MostArentHurt (List.replicate 12 0 ++ [-20]) = true ∧
    MostGain (List.replicate 12 0 ++ [-20]) = false := by decide

end Phrases

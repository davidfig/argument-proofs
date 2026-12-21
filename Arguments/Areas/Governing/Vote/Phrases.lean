import Arguments.Areas.Governing.Say.Phrases

/-! ## Whether there's a next vote

Losing a vote isn't the end if there's another one, and minds can change before then. So this adds who could
stop a ruler from ending the vote. -/

/-- A way of being ruled, and what would keep it. -/
structure Lasting (n : Nat) where
  now : Regime n
  /-- If the ruler tries to end the vote, are they stopped, given who resists? -/
  endingStopped : (Fin n → Bool) → Bool

/-- What's left once the vote is ended: no lawful way to remove the ruler, or whoever was meant to. People can
still rise up, and that's another question. -/
def Lasting.after {n : Nat} (l : Lasting n) : Regime n :=
  { l.now with removed := fun _ => false, keepersReplaced := fun _ => false }

namespace Phrases
variable {n : Nat} (l : Lasting n)

/-- If this large a part of the people resist (one in `oneIn`), a ruler can't end the vote, however many others
back them. -/
@[phrase "good government"]
def TheVoteWouldSurvive (oneIn : Nat) : Prop := ∀ w, n ≤ oneIn * count w → l.endingStopped w = true

end Phrases

/-! ## Cases -/

namespace Cases
open Phrases

/-! ### Whether there's a next vote -/

/-- They're stopped if at least a third resist. -/
def aThirdCanStopIt : (Fin 5 → Bool) → Bool := fun w => decide (5 ≤ 3 * count w)

/-- Most people could vote a ruler out, but nothing stops the ruler from ending the vote. CLEAR: a complaint,
before it's ever done. Ruled by the library's owner, 2026-12-21. -/
@[clear_case] def rulerCouldEndTheVote : Lasting 5 := ⟨badlyRuledButCanVote, nothingRemovesThem⟩
/-- A ruler could end the vote if half the people went along. OPEN: whoever wins once could win for good. But in
some steady democracies a bare majority can change how people vote, and many there wouldn't call it a wrong. -/
@[open_case] def mostCouldEndTheVote : Lasting 5 := ⟨badlyRuledButCanVote, mostCanRemoveThem⟩
/-- A bad ruler has most people's backing for now, minds can change, and a third of the people can stop the
vote from being ended. CLEAR: no complaint about the vote. They lost, and there's a next time. -/
@[clear_case] def lostButTheVoteIsSafe : Lasting 5 := ⟨badlyRuledButCanVote, aThirdCanStopIt⟩

end Cases

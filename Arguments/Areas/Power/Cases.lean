import Arguments.Areas.Power.Phrases

/-! The bank of cases about power. Every definition and claim in this area answers to these, so a new
case re-tests everything older.

* `@[clear_case]`: nearly everyone judges it the same way. An accepted claim has to say so.
* `@[open_case]`: people disagree. An `@[open_question]` has to show both answers are still possible.

Any argument can add cases in its own file. -/

namespace Cases
open Phrases

/-! ## Three people

I'm the third. `life` is what I do with my own life, `shirt` is a trifle that's also
mine, and `road` is shared. -/

inductive Issue where
  | life | shirt | road
  deriving DecidableEq

open Issue

def line : Issue → Whose
  | life => .mine | shirt => .mine | road => .shared

/-- Everyone wants the same. -/
def agree : Wants 3 Issue := fun _ _ => true
/-- The other two want the opposite of what I want. -/
def opposed : Wants 3 Issue := fun p _ => decide (p = 2)

/-- One person decides everything, and doesn't want what I want. CLEAR: not free. -/
@[clear_case] def cruelMaster : Situation 3 Issue := ⟨fun w i => w 0 i, opposed, 2, line⟩

/-- One person decides everything, and happens to want what I want. CLEAR: not free. A slave with
a kind owner is still a slave. -/
@[clear_case] def kindMaster : Situation 3 Issue := ⟨fun w i => w 0 i, agree, 2, line⟩

/-- Every matter goes to a fair vote, my own life included, and I'm outvoted. CLEAR: not free. A
fair vote to enslave me still enslaves me. -/
@[clear_case] def enslavedByVote : Situation 3 Issue := ⟨majority, opposed, 2, line⟩

/-- A master decides everything but lets me choose my shirt. CLEAR: not free. -/
@[clear_case] def shirtOnly : Situation 3 Issue :=
  ⟨fun w i => if i = shirt then w 2 i else w 0 i, agree, 2, line⟩

/-- My life and my shirt are up to me. The road goes to a fair vote, and I lose. CLEAR: free.
Losing a vote about a road doesn't make me unfree. -/
@[clear_case] def lostTheVote : Situation 3 Issue :=
  ⟨fun w i => if i = road then majority w i else w 2 i, opposed, 2, line⟩

/-- My life and my shirt are up to me. The road changes only if all three of us agree, and the other two
want the opposite of me. CLEAR: free in the sense that matters for power, since nobody has power over
what's mine. It tells an equal say apart from shared affairs going as most want: everyone's vote counts the
same here, and the majority still can't move the road. -/
@[clear_case] def roadNeedsEveryone : Situation 3 Issue :=
  ⟨fun w i => if i = road then decide (count (fun p => w p road) = 3) else w 2 i, opposed, 2, line⟩

/-! ### Two situations where people don't agree about freedom -/

/-- My own life is up to me and nobody can change that, but someone else decides everything shared. A
resident with full rights and no vote. CLEAR, but only about this: nobody has power over what's
theirs. Whether they're treated as an equal is open, and that's in `Areas/Standing`. -/
@[clear_case] def protectedOutsider : Situation 3 Issue :=
  ⟨fun w i => if i = road then w 0 i else w 2 i, agree, 2, line⟩

/-- The other two could take over my life if they agreed, but neither wants to. CLEAR: not free. It was
open, as a tolerant majority, until it turned out to be the same situation as being owned by two kind
people who have to agree (`Ideas.Free.two_owners_are_a_majority`). A few people who could overrule you
are enough. Ruled by David, 2026-12-21. -/
@[clear_case] def tolerantMajority : Situation 3 Issue := ⟨majority, agree, 2, line⟩

/-- Five people, and any three others could take over my life, but nobody wants to. OPEN: is three
still a few? -/
@[open_case] def toleratedByFive : Situation 5 Issue := ⟨majority, fun _ _ => true, 4, line⟩

/-! ## Where a want comes from -/

/-- Someone else sets my want at will. CLEAR: not free. -/
def puppet : Mind := ⟨fun now _ => now⟩
/-- My want comes from how I was brought up. CLEAR: no bar to being free, or nobody is. -/
def raised : Mind := ⟨fun _ past => past⟩

/-- Everything is up to me, but someone else sets what I want. CLEAR: not free. -/
@[clear_case] def happyPuppet : Life 3 Issue := ⟨lostTheVote, puppet⟩

end Cases

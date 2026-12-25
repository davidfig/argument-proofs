import Arguments.Freedom.Free
import Arguments.Core.Record

/-! Every phrase for "free" tried on every case, worked out by going through all 512 ways three
people can want three things. If two rows match, the phrases may be the same idea, or there's a case
missing that would tell them apart. -/

namespace Power
open Phrases Cases Issue Ideas.Free

def want (a b c d e f g h i : Bool) : Wants 3 Issue
  | 0, life => a | 0, shirt => b | 0, road => c
  | 1, life => d | 1, shirt => e | 1, road => f
  | 2, life => g | 2, shirt => h | 2, road => i

theorem every_want (P : Wants 3 Issue → Prop) :
    (∀ w, P w) ↔ ∀ a b c d e f g h i, P (want a b c d e f g h i) := by
  refine ⟨fun h _ _ _ _ _ _ _ _ _ => h _, fun h w => ?_⟩
  have e : w = want (w 0 life) (w 0 shirt) (w 0 road) (w 1 life) (w 1 shirt) (w 1 road)
      (w 2 life) (w 2 shirt) (w 2 road) := by
    funext p i
    match p, i with
    | 0, life => rfl | 0, shirt => rfl | 0, road => rfl
    | 1, life => rfl | 1, shirt => rfl | 1, road => rfl
    | 2, life => rfl | 2, shirt => rfl | 2, road => rfl
  rw [e]; exact h _ _ _ _ _ _ _ _ _

theorem every_issue (P : Issue → Prop) : (∀ i, P i) ↔ P life ∧ P shirt ∧ P road :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ i => by cases i <;> assumption⟩

instance {P : Wants 3 Issue → Prop} [DecidablePred P] : Decidable (∀ w, P w) :=
  decidable_of_iff _ (every_want P).symm
instance {P : Issue → Prop} [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff _ (every_issue P).symm

instance (s : Situation 3 Issue) : Decidable (GetsTheirWay s) := by unfold GetsTheirWay; infer_instance
instance (s : Situation 3 Issue) : Decidable (GetsTheirWayInTheirOwnAffairs s) := by
  unfold GetsTheirWayInTheirOwnAffairs; infer_instance
instance (s : Situation 3 Issue) : Decidable (NobodyCouldInterfere s) := by
  unfold NobodyCouldInterfere; infer_instance
instance (s : Situation 3 Issue) : Decidable (SharedAffairsGoAsMostWant s) := by
  unfold SharedAffairsGoAsMostWant; infer_instance
instance (s : Situation 3 Issue) (t : Nat) : Decidable (LeftAloneUnlessAtLeast s t) := by
  unfold LeftAloneUnlessAtLeast; infer_instance

def situations : List (Lean.Name × Situation 3 Issue) := [
  (``cruelMaster, cruelMaster), (``kindMaster, kindMaster), (``enslavedByVote, enslavedByVote),
  (``shirtOnly, shirtOnly), (``lostTheVote, lostTheVote), (``protectedOutsider, protectedOutsider),
  (``tolerantMajority, tolerantMajority), (``roadNeedsEveryone, roadNeedsEveryone)]

def row (P : Situation 3 Issue → Prop) [DecidablePred P] : List (Option Bool) :=
  situations.map fun s => some (decide (P s.2))

/-! An equal say asks about pairs of ways to want things, too many to go through, so these are proved. -/

def holds {p : Prop} (_ : p) : Option Bool := some true
def fails {p : Prop} (_ : ¬ p) : Option Bool := some false

/-- If person 0 decides the road alone, who wants it matters, and not only how many. -/
theorem one_decider {s : Situation 3 Issue} (shared : s.line road = .shared)
    (alone : ∀ w, s.rule w road = w 0 road) : ¬ HasAnEqualSayInSharedAffairs s := fun h => by
  have := (h road shared).1 (fun p _ => decide (p = 0)) (fun p _ => decide (p = 1)) (by decide)
  rw [alone, alone] at this; exact absurd (this rfl) (by decide)

/-- With the road needing everyone, every vote counts the same and mine can block it. -/
theorem unanimous_equal_say : HasAnEqualSayInSharedAffairs roadNeedsEveryone := fun i shared => by
  cases i
  · exact absurd shared (by decide)
  · exact absurd shared (by decide)
  · refine ⟨fun w w' le h => ?_, fun _ _ => true, fun p _ => decide (p ≠ 2),
      fun q hq => funext fun _ => by have h2 : q ≠ 2 := hq; simp [h2], by decide⟩
    have most : ayes w' road ≤ 3 := by
      have := List.countP_le_length (p := fun p => w' p road) (l := List.finRange 3)
      simpa [ayes, count] using this
    simp only [roadNeedsEveryone, ite_true, decide_eq_true_eq] at h ⊢
    unfold ayes at le most
    omega

def equalSay : List (Option Bool) := [
  fails (one_decider (s := cruelMaster) rfl fun _ => rfl),
  fails (one_decider (s := kindMaster) rfl fun _ => rfl),
  holds equal_say_frees_the_enslaved,
  fails (one_decider (s := shirtOnly) rfl fun _ => rfl),
  holds lost_the_vote_say,
  fails (one_decider (s := protectedOutsider) rfl fun _ => rfl),
  holds (p := HasAnEqualSayInSharedAffairs tolerantMajority) majority_equal_say,
  holds unanimous_equal_say]

/-! The case with five people has too many ways to want things to go through, so it's proved too. -/

theorem five_own_way : GetsTheirWay toleratedByFive := fun i => by cases i <;> decide
theorem five_equal_say : HasAnEqualSayInSharedAffairs toleratedByFive := fun i _ =>
  ⟨fun w w' h => by simp only [toleratedByFive, majority, decide_eq_true_eq]; omega,
    fun p _ => decide (2 ≤ p.val), fun p _ => decide (p.val = 2 ∨ p.val = 3),
    fun q hq => funext fun _ => (by decide : ∀ q : Fin 5, q ≠ 4 →
      decide (2 ≤ q.val) = decide (q.val = 2 ∨ q.val = 3)) q hq,
    by cases i <;> decide⟩
theorem five_could_interfere : ¬ NobodyCouldInterfere toleratedByFive := fun h =>
  absurd (h (fun p _ => decide (3 ≤ p.val)) life rfl) (by decide)

/-- For a phrase that says two others both hold. -/
def both (a b : List (Option Bool)) : List (Option Bool) :=
  a.zipWith (fun x y => do return (← x) && (← y)) b

/-- The two combined phrases are their parts together, so their rows are worked out from the parts' rows. -/
theorem secure_and_say_is_the_phrase {n : Nat} {I : Type} (s : Situation n I) :
    NobodyCouldInterfereAndEqualSay s ↔ NobodyCouldInterfere s ∧ HasAnEqualSayInSharedAffairs s := Iff.rfl
theorem guarded_and_say_is_the_phrase {n : Nat} {I : Type} (s : Situation n I) (t : Nat) :
    LeftAloneUnlessManyAndEqualSay s t ↔ LeftAloneUnlessAtLeast s t ∧ HasAnEqualSayInSharedAffairs s := Iff.rfl

@[table] def freedomTable : Table where
  cases := situations.map (·.1) ++ [``toleratedByFive]
  rows :=
    let secure := row NobodyCouldInterfere ++ [fails five_could_interfere]
    -- At three, since two is too few (`Power.TwoCouldTakeOver`).
    let guarded := row (LeftAloneUnlessAtLeast · 3) ++ [holds (p := LeftAloneUnlessAtLeast toleratedByFive 3) (more_people_more_guarded 2 4)]
    let say := equalSay ++ [holds five_equal_say]
    [(``GetsTheirWay, row GetsTheirWay ++ [holds five_own_way]),
    (``GetsTheirWayInTheirOwnAffairs, row GetsTheirWayInTheirOwnAffairs ++ [holds (p := GetsTheirWayInTheirOwnAffairs toleratedByFive) fun i _ => five_own_way i]),
    (``HasAnEqualSayInSharedAffairs, say),
    (``SharedAffairsGoAsMostWant, row SharedAffairsGoAsMostWant ++
      [holds (p := SharedAffairsGoAsMostWant toleratedByFive) fun _ _ _ => rfl]),
    (``NobodyCouldInterfere, secure),
    (``LeftAloneUnlessAtLeast, guarded),
    (``NobodyCouldInterfereAndEqualSay, matching @secure_and_say_is_the_phrase (both secure say)),
    (``LeftAloneUnlessManyAndEqualSay, matching @guarded_and_say_is_the_phrase (both guarded say))]

end Power

import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Cases

/-! What is it to be free?

This file starts from an idea, not an author. Madison and Brutus are cited where a thought came
from them, but nothing here is an attempt to be faithful to either.

The method:
1. Model the smallest thing that can be free or not: people, what each wants, and a rule that
   turns everyone's wants into what happens.
2. Write down clear cases: situations almost everyone would judge the same way.
3. Try rival definitions against them. A definition that gets a clear case wrong is out.
4. Where two survivors disagree, that case is the real question.
5. Then ask what the survivors say about size: can a government be both free and large?

The clear cases do the anchoring, so they're the first place to object. -/

namespace Ideas.Free
open Phrases Cases

/-! ## The model and the rival definitions

Both are in `Areas/Power/Phrases.lean`, where any argument can use them. The rivals are phrases there, because
"free" was seven ideas sharing a word. -/

/-- Being secure is being guarded against any number of people. -/
theorem secure_is_guarded {n : Nat} {I : Type} (s : Situation n I) (h : NobodyCouldInterfere s) (t : Nat) :
    LeftAloneUnlessAtLeast s t :=
  ⟨fun i mine => h s.actual i mine, fun w i mine differs => absurd (h w i mine) differs⟩

/-! ## The cases

They're in `Areas/Power/Cases.lean`, since every argument about power gets tested on them. -/

open Issue

/-! ## The trials -/

/-- A definition of freedom, tried on three people and these issues. -/
abbrev Definition := Situation 3 Issue → Prop

/-- Gets every clear case right. -/
structure Survives (d : Definition) : Prop where
  cruel : ¬ d cruelMaster
  kind : ¬ d kindMaster
  voted : ¬ d enslavedByVote
  shirt : ¬ d shirtOnly
  road : d lostTheVote

/-- The laws are what I want: calls the kind owner's slave free. -/
theorem own_way_frees_the_slave : GetsTheirWay kindMaster := fun _ => rfl
/-- …and calls anyone who loses a vote unfree. -/
theorem own_way_forbids_losing : ¬ GetsTheirWay lostTheVote := fun h => absurd (h road) (by decide)

/-- Left alone: calls the kind owner's slave free. -/
theorem left_alone_frees_the_slave : GetsTheirWayInTheirOwnAffairs kindMaster := fun _ _ => rfl

/-- One vote can decide a road among three people. -/
theorem majority_equal_say : HasAnEqualSayInSharedAffairs (⟨majority, opposed, 2, line⟩ : Situation 3 Issue) :=
  fun i _ => ⟨fun w w' h => by simp only [majority, decide_eq_true_eq]; omega,
    fun p _ => decide (p ≠ 0), fun p _ => decide (p = 1),
    fun q hq => funext fun _ =>
      (by decide : ∀ q : Fin 3, q ≠ 2 → decide (q ≠ 0) = decide (q = 1)) q hq,
    by cases i <;> decide⟩

/-- An equal say: calls someone enslaved by a fair vote free. -/
theorem equal_say_frees_the_enslaved : HasAnEqualSayInSharedAffairs enslavedByVote := majority_equal_say

theorem own_way_out : ¬ Survives GetsTheirWay := fun h => h.kind own_way_frees_the_slave
theorem left_alone_out : ¬ Survives GetsTheirWayInTheirOwnAffairs := fun h => h.kind left_alone_frees_the_slave
theorem equal_say_out : ¬ Survives HasAnEqualSayInSharedAffairs := fun h => h.voted equal_say_frees_the_enslaved

theorem lost_the_vote_secure : NobodyCouldInterfere lostTheVote := fun w i mine => by
  cases i <;> first | rfl | exact absurd mine (by decide)

theorem lost_the_vote_say : HasAnEqualSayInSharedAffairs lostTheVote := fun i shared => by
  cases i
  · exact absurd shared (by decide)
  · exact absurd shared (by decide)
  · exact majority_equal_say road rfl

/-- One person is enough to take my life over, so I'm not guarded against two. -/
theorem guarded_survives : Survives (LeftAloneUnlessAtLeast · 2) where
  cruel h := absurd (h.1 life rfl) (by decide)
  kind h := absurd (h.2 (fun p _ => decide (p ≠ 0)) life rfl (by decide)) (by decide)
  voted h := absurd (h.1 life rfl) (by decide)
  shirt h := absurd (h.2 (fun p _ => decide (p ≠ 0)) life rfl (by decide)) (by decide)
  road := secure_is_guarded _ lost_the_vote_secure 2

theorem secure_survives : Survives NobodyCouldInterfere where
  cruel h := guarded_survives.cruel (secure_is_guarded _ h 2)
  kind h := guarded_survives.kind (secure_is_guarded _ h 2)
  voted h := guarded_survives.voted (secure_is_guarded _ h 2)
  shirt h := guarded_survives.shirt (secure_is_guarded _ h 2)
  road := lost_the_vote_secure

theorem secure_with_say_survives : Survives NobodyCouldInterfereAndEqualSay where
  cruel h := secure_survives.cruel h.1
  kind h := secure_survives.kind h.1
  voted h := secure_survives.voted h.1
  shirt h := secure_survives.shirt h.1
  road := ⟨lost_the_vote_secure, lost_the_vote_say⟩

theorem guarded_with_say_survives : Survives (LeftAloneUnlessManyAndEqualSay · 2) where
  cruel h := guarded_survives.cruel h.1
  kind h := guarded_survives.kind h.1
  voted h := guarded_survives.voted h.1
  shirt h := guarded_survives.shirt h.1
  road := ⟨guarded_survives.road, lost_the_vote_say⟩

/-! ## Where the survivors split: the two real questions -/

/-- Question 1: is a say part of freedom, or only a way of protecting it? -/
theorem split_on_the_outsider : NobodyCouldInterfere protectedOutsider ∧ ¬ NobodyCouldInterfereAndEqualSay protectedOutsider :=
  ⟨fun w i mine => by cases i <;> first | rfl | exact absurd mine (by decide),
   fun h => absurd ((h.2 road rfl).1 (fun p _ => decide (p = 0)) (fun p _ => decide (p = 1))
     (by decide) rfl) (by decide)⟩

/-- Question 2: am I free if enough people *could* take it away but don't want to? -/
theorem split_on_the_majority : LeftAloneUnlessAtLeast tolerantMajority 2 ∧ ¬ NobodyCouldInterfere tolerantMajority := by
  refine ⟨⟨fun i _ => by cases i <;> decide, fun w i _ differs => ?_⟩,
    fun h => absurd (h opposed life rfl) (by decide)⟩
  have key : ∀ a b c : Bool,
      decide (3 < 2 * count (n := 3) (fun p => if p = 0 then a else if p = 1 then b else c)) ≠ c →
      2 ≤ count (n := 3) (fun p => (if p = 0 then a else if p = 1 then b else c) != c) := by
    decide
  have eta : (fun p : Fin 3 => if p = 0 then w 0 i else if p = 1 then w 1 i else w 2 i) =
      fun p => w p i := by
    funext p
    match p with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have k := key (w 0 i) (w 1 i) (w 2 i)
  have e2 : (fun p : Fin 3 =>
      (if p = 0 then w 0 i else if p = 1 then w 1 i else w 2 i) != w 2 i) =
      fun p => w p i != w 2 i := by
    funext p
    exact congrArg (· != w 2 i) (congrFun eta p)
  rw [eta, e2] at k
  exact k differs

/-! ## Two kind owners

A couple owns me. What they agree on happens, and I get my way only when they disagree. If one kind
owner makes a slave, two should too. -/

def twoOwners : Situation 3 Issue := ⟨fun w i => if w 0 i = w 1 i then w 0 i else w 2 i, agree, 2, line⟩

/-- But among three people that *is* majority rule. The couple and the tolerant majority are one and the
same situation. So either the couple's slave is free, or nobody is free who could be outvoted on their
own life, or the model is missing something, such as two people acting as one. -/
theorem two_owners_are_a_majority : twoOwners = tolerantMajority := by
  unfold twoOwners tolerantMajority
  congr 1
  funext w i
  have key : ∀ a b c : Bool, (if a = b then a else c) =
      decide (3 < 2 * count (n := 3) (fun p => if p = 0 then a else if p = 1 then b else c)) := by decide
  rw [key]
  unfold majority ayes
  have eta : (fun p : Fin 3 => if p = 0 then w 0 i else if p = 1 then w 1 i else w 2 i) = fun p => w p i := by
    funext p
    match p with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  rw [eta]

/-- So being guarded against two calls the couple's slave free, and that's wrong: two is too few. The
`guarded_survives` above passed only because every master it was tried on was one person. -/
theorem guarded_frees_two_owners_slave : LeftAloneUnlessAtLeast twoOwners 2 :=
  two_owners_are_a_majority ▸ split_on_the_majority.1

/-- The side with fewer votes always wins. Only the number of votes counts and mine can decide, so the
first version of "an equal say" allowed it. It isn't a say if voting for something hurts it. -/
def fewestWin : Situation 3 Issue := ⟨fun w i => !majority w i, agree, 2, fun _ => .shared⟩
theorem fewest_win_isnt_a_say : ¬ HasAnEqualSayInSharedAffairs fewestWin := fun h =>
  absurd ((h road rfl).1 (fun _ _ => false) (fun _ _ => true) (by decide) (by decide)) (by decide)

/-! ## Under every survivor: the line

Every survivor leans on `line`: what counts as mine. Can that be avoided? -/

/-- Two issues, one up to me and one put to a vote that I lose. -/
def oneEach : Wants 3 Bool → Bool → Bool := fun w i => if i then w 2 i else majority w i
def oneEachWants : Wants 3 Bool := fun p _ => decide (p = 2)

/-- Read one way: my life is up to me and I lose the vote on the road. Clearly free. -/
def lifeIsMine : Situation 3 Bool :=
  ⟨oneEach, oneEachWants, 2, fun i => if i then .mine else .shared⟩
/-- Read the other way: my shirt is up to me and I lose the vote on my life. Clearly not free. -/
def lifeIsVoted : Situation 3 Bool := ⟨oneEach, oneEachWants, 2, fun _ => .mine⟩

theorem line_tells_them_apart : NobodyCouldInterfere lifeIsMine ∧ ¬ NobodyCouldInterfere lifeIsVoted :=
  ⟨fun w i mine => by cases i <;> first | rfl | exact absurd mine (by decide),
   fun h => absurd (h oneEachWants false rfl) (by decide)⟩

/-- No definition that looks only at who controls what, and what people want, can get both right:
the two situations are the same in every way but the line. Freedom can't be read off power alone.
Something has to say which matters count, either because they're yours or because they're important, as
a life is and a shirt isn't. This model only has the first. -/
theorem power_alone_is_not_enough
    (d : (Wants 3 Bool → Bool → Bool) → Wants 3 Bool → Fin 3 → Prop) :
    ¬ (d lifeIsMine.rule lifeIsMine.actual lifeIsMine.me ∧
       ¬ d lifeIsVoted.rule lifeIsVoted.actual lifeIsVoted.me) :=
  fun ⟨yes, no⟩ => no yes

/-- And whoever draws the line can define anyone free: a master who says nothing is yours has
"secure" slaves. So the line can't be left to whoever holds the power. -/
theorem empty_line_frees_everyone {n : Nat} {I : Type} (rule : Wants n I → I → Bool)
    (actual : Wants n I) (me : Fin n) : NobodyCouldInterfere ⟨rule, actual, me, fun _ => .theirs⟩ :=
  fun _ _ mine => nomatch mine

/-! ## Size

Counting facts first. -/

theorem count_not {n : Nat} (f : Fin n → Bool) : count f + count (fun p => !f p) = n := by
  have h := List.length_eq_countP_add_countP f (l := List.finRange n)
  simp only [List.length_finRange] at h
  simp only [count]
  have : (List.finRange n).countP (fun p => !f p) =
      (List.finRange n).countP (fun a => decide ¬ f a = true) :=
    List.countP_congr (by intro x _; simp)
  omega

/-- To overrule me by majority in a group of `2k+1`, at least `k+1` people must be against me. -/
theorem overruling_takes_a_majority {k : Nat} {I : Type} (w : Wants (2*k+1) I) (i : I)
    (me : Fin (2*k+1)) (h : majority w i ≠ w me i) : k + 1 ≤ against w me i := by
  have total := count_not (fun p => w p i)
  unfold majority ayes at h
  unfold against
  cases hm : w me i with
  | true =>
    have e : (fun p => w p i != true) = fun p => !w p i := by funext p; cases w p i <;> rfl
    rw [hm] at h; rw [e]
    have : ¬ (2*k+1 < 2 * count fun p => w p i) := fun c => h (decide_eq_true c)
    omega
  | false =>
    have e : (fun p => w p i != false) = fun p => w p i := by funext p; cases w p i <;> rfl
    rw [hm] at h; rw [e]
    have : 2*k+1 < 2 * count fun p => w p i :=
      Classical.byContradiction fun c => h (decide_eq_false c)
    omega

/-! ### Everyone can be free, at any size -/

/-- Each person's life is their own issue (`some p`), and one more issue is shared (`none`).
Everyone decides their own life, and the shared issue goes to a vote. -/
def openRule {n : Nat} (w : Wants n (Option (Fin n))) : Option (Fin n) → Bool
  | some p => w p (some p)
  | none => majority w none

/-- The same society, seen by `me`. -/
def openSociety {n : Nat} (actual : Wants n (Option (Fin n))) (me : Fin n) :
    Situation n (Option (Fin n)) :=
  ⟨openRule, actual, me, fun
    | some p => if p = me then .mine else .theirs
    | none => .shared⟩

theorem count_below {n m : Nat} (h : m ≤ n) : count (fun p : Fin n => decide (p.val < m)) = m := by
  have e : count (fun p : Fin n => decide (p.val < m)) =
      (List.range n).countP (fun j => decide (j < m)) := by
    have vals : List.range n = (List.finRange n).map (·.val) :=
      List.ext_getElem (by simp) (by intro i _ _; simp)
    rw [vals, List.countP_map]; rfl
  rw [e]
  have : ∀ n, (List.range n).countP (fun j => decide (j < m)) = min n m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, ih]
      by_cases c : n < m <;> simp [c] <;> omega
  rw [this]; omega

theorem count_one {n : Nat} (me : Fin n) : count (fun p => p == me) = 1 := by
  have := (List.nodup_finRange n).count (a := me)
  simpa [count, List.count] using this

/-- Asking for more people doesn't settle it for good. Whatever number you pick, that many owners who
have to agree can own someone who counts as guarded against them. So a number can't be all there is to it. -/
def manyOwners (t : Nat) : Situation (t + 1) Unit :=
  ⟨fun w i => if against w (Fin.last t) i = t then !w (Fin.last t) i else w (Fin.last t) i,
    fun _ _ => true, Fin.last t, fun _ => .mine⟩
theorem no_number_is_enough (t : Nat) (some_owner : 0 < t) :
    LeftAloneUnlessAtLeast (manyOwners t) t ∧ ¬ NobodyCouldInterfere (manyOwners t) := by
  refine ⟨⟨fun i _ => ?_, fun w i _ d => ?_⟩, fun h => ?_⟩
  · have z : against (fun (_ : Fin (t+1)) (_ : Unit) => true) (Fin.last t) i = 0 := by simp [against, count]
    exact if_neg fun e => absurd (z.symm.trans e) (by omega)
  · refine Classical.byContradiction fun c => d ?_
    show (if against w (Fin.last t) i = t then _ else _) = _
    rw [if_neg (by have : ¬ t ≤ against w (Fin.last t) i := c; omega)]
    rfl
  · have := h (fun p _ => p == Fin.last t) () rfl
    have all : against (fun (p : Fin (t+1)) (_ : Unit) => p == Fin.last t) (Fin.last t) () = t := by
      have c := count_not (fun p : Fin (t+1) => p == Fin.last t)
      rw [count_one] at c
      have e : against (fun (p : Fin (t+1)) (_ : Unit) => p == Fin.last t) (Fin.last t) () =
          count (fun p : Fin (t+1) => !(p == Fin.last t)) := by simp [against]
      omega
    simp [manyOwners, all] at this

/-- Taking one person out of a group that has them lowers the count by one. -/
theorem count_without {n : Nat} (f : Fin n → Bool) (me : Fin n) (h : f me = true) :
    count (fun p => f p && !(p == me)) + 1 = count f := by
  rw [← count_one me]
  unfold count
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    by_cases c : a = me
    · subst c; simp [h]; omega
    · simp [c]; omega

/-- In any group of odd size, there's a way for the others to vote that leaves it up to me. -/
theorem my_vote_can_decide (k : Nat) (me : Fin (2*k+1)) :
    ∃ f g : Fin (2*k+1) → Bool, (∀ q, q ≠ me → f q = g q) ∧ count f = k + 1 ∧ count g = k := by
  have low : count (fun p : Fin (2*k+1) => decide (p.val < k+1)) = k+1 := count_below (by omega)
  have low' : count (fun p : Fin (2*k+1) => decide (p.val < k)) = k := count_below (by omega)
  have flip := count_not (fun p : Fin (2*k+1) => decide (p.val < k))
  have build : ∀ f : Fin (2*k+1) → Bool, f me = true → count f = k+1 →
      ∃ f g : Fin (2*k+1) → Bool, (∀ q, q ≠ me → f q = g q) ∧ count f = k + 1 ∧ count g = k :=
    fun f hf c => ⟨f, fun p => f p && !(p == me), fun q hq => by simp [hq], c, by
      have := count_without f me hf; omega⟩
  by_cases c : me.val < k+1
  · exact build _ (decide_eq_true c) low
  · exact build (fun p => !decide (p.val < k)) (by simp; omega) (by omega)

/-- **A society that votes on everything shared can be both free and large, as far as the meaning of the
words goes.** It says nothing about republics with representatives or districts, where the same number
of votes can win or lose depending on where they are. At any odd size, whatever people want, every single person is free by the strictest survivor. So "large
societies can't be free" can't be settled by definition. It has to be a claim about the world:
that such a rule wouldn't last, or wouldn't be kept. -/
theorem everyone_free_at_any_size (k : Nat) (actual : Wants (2*k+1) (Option (Fin (2*k+1)))) :
    ∀ me, NobodyCouldInterfereAndEqualSay (openSociety actual me) := by
  intro me
  refine ⟨fun w i mine => ?_, fun i shared => ?_⟩
  · cases i with
    | none => exact absurd mine (by simp [openSociety])
    | some p =>
      by_cases c : p = me
      · subst c; rfl
      · exact absurd mine (by simp [openSociety, c])
  · cases i with
    | some p => exact absurd shared (by simp only [openSociety]; split <;> simp)
    | none =>
      refine ⟨fun w w' h => by simp only [openSociety, openRule, majority, decide_eq_true_eq]; omega, ?_⟩
      obtain ⟨f, g, same, cf, cg⟩ := my_vote_can_decide k me
      refine ⟨fun p _ => f p, fun p _ => g p, fun q hq => funext fun _ => same q hq, ?_⟩
      have a : majority (fun p (_ : Option (Fin (2*k+1))) => f p) none = true := by
        simp only [majority, ayes, cf]; exact decide_eq_true (by omega)
      have b : majority (fun p (_ : Option (Fin (2*k+1))) => g p) none = false := by
        simp only [majority, ayes, cg]; exact decide_eq_false (by omega)
      show majority (fun p (_ : Option (Fin (2*k+1))) => f p) none ≠
        majority (fun p (_ : Option (Fin (2*k+1))) => g p) none
      rw [a, b]; decide

/-! ### What size does change: how much of each half -/

/-- **Size helps one half of freedom.** Where a tolerant majority could take my life over, the
number of people who'd have to turn against me grows with the group. (Madison's side: Fed 10.)
CORRECTED in `Keeping.lean`: this holds because everyone here is equally strong. It's spread that
guards you, not size. -/
theorem more_people_more_guarded (k : Nat) (me : Fin (2*k+1)) :
    LeftAloneUnlessAtLeast (⟨majority, fun _ _ => true, me, line⟩ : Situation (2*k+1) Issue) (k+1) := by
  refine ⟨fun i _ => ?_, fun w i _ h => overruling_takes_a_majority w i me h⟩
  have : count (fun _ : Fin (2*k+1) => true) = 2*k+1 := by simp [count]
  simp only [majority, ayes, this]
  exact decide_eq_true (by omega)

/-- Of all the ways `m` other people can vote, how many leave my vote to decide it: an exact
tie among them. Each way is a number below `2^m`, read as bits. -/
def tiesAmong (m : Nat) : Nat :=
  (List.range (2^m)).countP fun v =>
    2 * ((List.range m).countP fun j => v.testBit j) == m

/-- **Size hurts the other half.** The number of ways the others can vote that leave it up to me,
out of all of them: 1 of 1, 2 of 4, 6 of 16, 20 of 64, 70 of 256, 252 of 1024 for groups of
1, 3, 5, 7, 9 and 11. (Brutus's side: in a large country the people's say is lost.) -/
theorem more_people_quieter_voice :
    [0, 2, 4, 6, 8, 10].map (fun m => (tiesAmong m, 2^m)) =
      [(1, 1), (2, 4), (6, 16), (20, 64), (70, 256), (252, 1024)] := by
  decide +kernel

#print axioms everyone_free_at_any_size
#print axioms guarded_with_say_survives

/-! ## The record -/

@[argument] def record : Argument where
  title := "What is it to be free?"
  area := `Areas.power
  question := "What does someone have to have before we call them free?"
  says := "Seven ideas share the word. Tried on clear cases, three fail and four survive, and every survivor needs something power alone can't give: a line between what's yours and what isn't."
  steps := [
    { verdict := .fails, by_ := ``left_alone_out,
      says := "Being left alone isn't enough: a kind owner's slave is left alone." },
    { verdict := .fails, by_ := ``equal_say_out,
      says := "Nor is an equal say: a fair vote to enslave you gives you one." },
    { verdict := .follows, by_ := ``secure_survives,
      says := "That nobody could interfere in your own affairs gets every clear case right." },
    { verdict := .splits, by_ := ``split_on_the_outsider,
      says := "Question one: is a say part of freedom, or a way of protecting it?" },
    { verdict := .splits, by_ := ``split_on_the_majority,
      says := "Question two: are you free if enough people could take it away and don't want to?" },
    { verdict := .follows, by_ := ``power_alone_is_not_enough,
      says := "No definition that looks only at who controls what can work. Something has to say which matters count." },
    { verdict := .follows, by_ := ``everyone_free_at_any_size,
      says := "A society of any odd size that votes on everything shared can have everyone free. That says nothing about republics with representatives." },
    { verdict := .follows, by_ := ``two_owners_are_a_majority,
      says := "Two kind owners who must agree are the very same situation as a tolerant majority of three." },
    { verdict := .breaks, by_ := ``guarded_frees_two_owners_slave,
      says := "Their slave isn't free, so needing two people to overrule you is too few." },
    { verdict := .fails, by_ := ``no_number_is_enough,
      says := "But no number settles it: that many owners who have to agree could still own you." },
    { verdict := .breaks, by_ := ``fewest_win_isnt_a_say,
      says := "And the first version of an equal say allowed a vote where the fewest win." }]
  opponent := "The clear cases aren't neutral. Whoever picks them picks the answer."
  endings := [
    .model "Two people acting as one count as two. The model can't say that they're one will.",
    .meaning "Which matters are yours? Taken up in \"What makes something yours?\"",
    .value "How few people able to overrule you is too few? More than two, at least."]
  adds := [`Phrases.GetsTheirWay, `Phrases.GetsTheirWayInTheirOwnAffairs, `Phrases.HasAnEqualSayInSharedAffairs, `Phrases.NobodyCouldInterfere, `Phrases.LeftAloneUnlessAtLeast, `Phrases.NobodyCouldInterfereAndEqualSay, `Phrases.LeftAloneUnlessManyAndEqualSay, `Cases.cruelMaster, `Cases.kindMaster, `Cases.enslavedByVote, `Cases.shirtOnly, `Cases.lostTheVote, `Cases.protectedOutsider, `Cases.tolerantMajority, `Power.CruelOwnersSlave, `Power.OnlyTheShirt, `Power.KindOwnersSlave, `Power.EnslavedByVote, `Power.LosingASharedVote, `Power.FullRightsNoVote, `Cases.toleratedByFive, `Power.TwoCouldTakeOver, `Power.ThreeCouldTakeOver]
  stage := .challenged

end Ideas.Free

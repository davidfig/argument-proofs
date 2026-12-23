import Arguments.Areas.Governing.Say.Phrases
import Arguments.Core.Settings

/-! What the library holds about one thing in dispute, with an open question for each place it can't yet decide. -/

/-- What's in dispute: who can object to having no say in who rules. -/
structure Governing.SayComplaint where
  /-- This person can object to having no say in who rules, or to nobody having one. -/
  complaintAboutHavingNoSay : {n : Nat} → Regime n → Prop

namespace Governing
open Phrases Cases

/-- A good governor whom nothing could remove still gives people a complaint. -/
@[claim] def GoodGovernor (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay goodHereditaryGovernor

/-- So does the bad son. -/
@[claim] def BadSon (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay theBadSon

/-- Being able to remove a ruler on paper isn't enough, if one friend can keep them in. -/
@[claim] def OneFriend (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay badRulerWithOneFriend

/-- A visitor can object to being ruled by someone nothing can stop. -/
@[claim] def VisitorUnderTheBadSon (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay visitorUnderTheBadSon

/-- Someone who can vote a bad ruler out, and would hear what the ruler did, doesn't have this complaint, though they may
have others. -/
@[claim] def CanVoteThemOut (c : SayComplaint) : Prop := ¬ c.complaintAboutHavingNoSay badlyRuledButCanVote

/-- Someone refused a vote that others have does. -/
@[claim] def RefusedTheVote (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay refusedTheVote

/-- Someone protected only by a council does too, whatever its size, if they aren't on it and nothing but who
they are keeps them off. -/
@[claim] def CouncilOfAnySize (c : SayComplaint) : Prop := ∀ {n : Nat} (council : Fin n → Bool) (well : Bool) (me : Fin n),
  council me = false → (∃ p, council p = true) → c.complaintAboutHavingNoSay (.of (councilDecides council) well me .noExcuse)

/-- For one, the islanders with a council of two. -/
@[claim] def ProtectedByACouncil (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay protectedByACouncil

/-- Someone whose council can be voted out doesn't. -/
@[claim] def ElectedCouncil (c : SayComplaint) : Prop := ¬ c.complaintAboutHavingNoSay electedCouncil

/-- Someone who can vote, and whom the same people outvote whatever happens, does. -/
@[claim] def AlwaysOutvoted (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay alwaysOutvoted

/-- Someone who can vote a bad ruler out, where nobody would hear what the ruler did, does: the power to
remove is no power if nobody would know to use it. -/
@[claim] def NobodyWouldHear (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay votedOutButNobodyHears

/-- A tourist doesn't. -/
@[claim] def Tourist (c : SayComplaint) : Prop := ¬ c.complaintAboutHavingNoSay touristWithNoVote

/-! Going through every way five people can object, to check who would go. -/

def whoObjects (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem each_way {P : (Fin 5 → Bool) → Prop} (h : ∀ a b c d e, P (whoObjects a b c d e)) (w) : P w := by
  have e : w = whoObjects (w 0) (w 1) (w 2) (w 3) (w 4) := by
    funext p
    match p with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  rw [e]; exact h _ _ _ _ _

theorem some_go : ∀ w : Fin 5 → Bool, 3 * 5 ≤ 4 * count w → onlySomeAreAsked w = true :=
  each_way (by decide)

theorem some_are_enough (b : Bool) (x : Excuse) : ABadRulerWouldGo (.of onlySomeAreAsked b 4 x : Regime 5) :=
  fun w h => .inl (some_go w h)

theorem most_go : ABadRulerWouldGo badlyRuledButCanVote := fun w h => .inl (decide_eq_true (by omega))

theorem nobody_goes {b : Bool} {x : Excuse} : ¬ ABadRulerWouldGo (.of nothingRemovesThem b 4 x : Regime 5) :=
  fun h => absurd (h (fun _ => true) (by decide)) (by simp [nothingRemovesThem])

theorem one_friend_keeps_them : ¬ ABadRulerWouldGo badRulerWithOneFriend := fun h =>
  absurd (h (fun p => decide (1 ≤ p.val)) (by decide)) (by decide)

/-- "They're well governed, so what's the problem?" -/
@[contested] def GoodRuleIsEnough (c : SayComplaint) : Prop :=
  ∀ {n : Nat} (g : Regime n), RuledWellNow g → ¬ c.complaintAboutHavingNoSay g

@[clash] theorem good_rule_isnt_enough (c : SayComplaint) (good : GoodRuleIsEnough c) (island : GoodGovernor c) :
    False := good goodHereditaryGovernor rfl island

/-- "A bad ruler would be removed, so what's the problem?" -/
@[contested] def SafeguardsAreEnough (c : SayComplaint) : Prop :=
  ∀ {n : Nat} (g : Regime n), ABadRulerWouldGo g → ¬ c.complaintAboutHavingNoSay g

@[clash] theorem safeguards_arent_enough (c : SayComplaint) (safe : SafeguardsAreEnough c) (refused : RefusedTheVote c) :
    False := safe refusedTheVote (some_are_enough _ _) refused

/-- OPEN: does someone too young to vote have a complaint? -/
@[open_question] def TooYoungToVote (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay tooYoungToVote

/-- OPEN: does someone who could vote, at a price? -/
@[open_question] def VoteAtAPrice (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay voteAtAPrice

/-- OPEN: is having no say a wrong when every ruler goes on time, whatever anyone thinks? -/
@[open_question] def GovernorsGoOnTime (c : SayComplaint) : Prop := c.complaintAboutHavingNoSay governorsGoOnTime

/-- "Then make the council bigger." -/
@[contested] def ABigEnoughCouncil (c : SayComplaint) : Prop := ∃ (n : Nat) (council : Fin n → Bool) (me : Fin n),
  council me = false ∧ (∃ p, council p = true) ∧ ¬ c.complaintAboutHavingNoSay (.of (councilDecides council) false me .noExcuse)

@[clash] theorem no_council_is_big_enough (c : SayComplaint) (big : ABigEnoughCouncil c) (any : CouncilOfAnySize c) :
    False := let ⟨_, council, me, off, someone, fine⟩ := big; fine (any council false me off someone)

/-! ## The open questions, and the library's answer for each way of settling them -/

/-- Whether being too young to vote for now is a good enough reason. -/
@[knob] def youthIsAReason : Knob := ⟨decl_name%⟩
/-- Whether being able to get a vote, at a price, is as good as having one. -/
@[knob] def priceIsAReason : Knob := ⟨decl_name%⟩
/-- Whether having no say is a wrong in itself, when nobody has one and bad rulers are removed anyway. -/
@[knob] def sayMattersInItself : Knob := ⟨decl_name%⟩

/-- Which reasons for having no say are good enough. -/
def goodReason (s : Settings) : Excuse → Bool
  | .noExcuse => false | .visiting => true | .tooYoung => (s.yes youthIsAReason) | .couldJoin => (s.yes priceIsAReason)

@[meaning] def sayComplaints (s : Settings) : SayComplaint where
  complaintAboutHavingNoSay g := (¬ ABadRulerWouldGo g ∨ ¬ WordWouldGetOut g) ∨ (goodReason s g.excuse = false ∧
    (LeftOutOfASayOthersHave g ∨ ((s.yes sayMattersInItself) = true ∧ ¬ HasASayInWhoRules g) ∨
      (g.alwaysBacks g.person = false ∧ HasASayInWhoRules g ∧ ¬ CouldEverTipIt g)))

theorem not_asked {b : Bool} {x : Excuse} : ¬ HasASayInWhoRules (.of onlySomeAreAsked b 4 x : Regime 5) :=
  fun ⟨_, h⟩ => h.elim (fun h => h rfl) fun h => h rfl

theorem first_vote_decides : onlySomeAreAsked (fun p => decide (p.val ≤ 1)) ≠
    onlySomeAreAsked (fun q => if q = 0 then !(decide (q.val ≤ 1)) else decide (q.val ≤ 1)) := by decide

theorem others_are : ∀ {b : Bool} {x : Excuse}, ∃ p, VoiceCounts (.of onlySomeAreAsked b 4 x : Regime 5) p :=
  ⟨0, fun p => decide (p.val ≤ 1), .inl first_vote_decides⟩

theorem my_vote_decides : mostCanRemoveThem (fun p => decide (2 ≤ p.val)) ≠
    mostCanRemoveThem (fun q => if q = 4 then !(decide (2 ≤ q.val)) else decide (2 ≤ q.val)) := by decide

theorem can_vote : HasASayInWhoRules badlyRuledButCanVote :=
  ⟨fun p => decide (2 ≤ p.val), .inl my_vote_decides⟩

/-- If nobody is asked, nobody has a say. -/
theorem nobody_asked (p : Fin 5) : ¬ VoiceCounts governorsGoOnTime p :=
  fun ⟨_, h⟩ => h.elim (fun h => h rfl) fun h => h rfl

/-- If nobody's objection can ever matter, then it makes no difference who objects. -/
theorem no_voices_no_difference {n : Nat} (g : Regime n) (none : ∀ p, ¬ VoiceCounts g p) (w v : Fin n → Bool) :
    g.removed w = g.removed v := by
  have step : ∀ k, g.removed (fun q => if q.val < k then v q else w q) = g.removed w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      by_cases hk : k < n
      · by_cases same : v ⟨k, hk⟩ = w ⟨k, hk⟩
        · congr 1; funext q
          by_cases e : q.val = k
          · have : q = ⟨k, hk⟩ := Fin.ext e
            subst this; simp [same]
          · have : (q.val < k + 1) = (q.val < k) := propext (by omega)
            simp [this]
        · refine Eq.symm (Classical.byContradiction fun c => none ⟨k, hk⟩ ⟨_, .inl fun h => c (h.trans ?_)⟩)
          congr 1; funext q
          by_cases e : q = ⟨k, hk⟩
          · subst e
            cases a : v ⟨k, hk⟩ <;> cases b : w ⟨k, hk⟩ <;> simp_all
          · have ne : q.val ≠ k := fun h => e (Fin.ext h)
            have : (q.val < k + 1) = (q.val < k) := propext (by omega)
            simp [this, e]
      · congr 1; funext q
        have a : q.val < k + 1 := by omega
        have b : q.val < k := by omega
        simp [a, b]
  have := step n
  simpa using this.symm

theorem off_the_council {n : Nat} (council : Fin n → Bool) (b : Bool) (me : Fin n) (x : Excuse)
    (off : council me = false) : ¬ HasASayInWhoRules (.of (councilDecides council) b me x) := fun ⟨w, h⟩ => h.elim (fun h => h (by
  show councilDecides council w = councilDecides council _
  unfold councilDecides
  have : (fun p => w p && council p) = fun p => (if p = me then !(w p) else w p) && council p := by
    funext p
    by_cases e : p = me
    · subst e; simp [off]
    · simp [e]
  rw [this])) fun h => h rfl

theorem the_council_has_a_say {n : Nat} (council : Fin n → Bool) (b : Bool) (me : Fin n) (x : Excuse)
    (someone : ∃ p, council p = true) : ∃ p, VoiceCounts (.of (councilDecides council) b me x) p :=
  Classical.byContradiction fun c => by
    have same : councilDecides council (fun _ => true) = councilDecides council (fun _ => false) :=
      no_voices_no_difference (.of (councilDecides council) b me x) (fun p h => c ⟨p, h⟩) _ _
    have pos : 0 < count council := by
      obtain ⟨p, h⟩ := someone
      exact List.countP_pos_iff.mpr ⟨p, List.mem_finRange p, h⟩
    have zero : count (fun _ : Fin n => false) = 0 := by simp [count]
    have eta : (count fun p => council p) = count council := rfl
    simp [councilDecides, zero] at same
    omega

theorem good_governor (s : Settings) : GoodGovernor (sayComplaints s) := .inl (.inl nobody_goes)

theorem bad_son (s : Settings) : BadSon (sayComplaints s) := .inl (.inl nobody_goes)

theorem one_friend (s : Settings) : OneFriend (sayComplaints s) := .inl (.inl one_friend_keeps_them)

theorem visitor (s : Settings) : VisitorUnderTheBadSon (sayComplaints s) := .inl (.inl nobody_goes)

theorem any_council (s : Settings) : CouncilOfAnySize (sayComplaints s) := fun council b me off someone =>
  .inr ⟨rfl, .inl ⟨off_the_council council b me _ off, the_council_has_a_say council b me _ someone⟩⟩

theorem council_of_two (s : Settings) : ProtectedByACouncil (sayComplaints s) :=
  any_council s _ false 4 (by decide) ⟨0, by decide⟩

/-- If nobody's mind is made up, having a say and being able to tip it are the same. -/
theorem could_tip {n : Nat} {g : Regime n} (open_minds : ∀ p, g.alwaysBacks p = false) (say : HasASayInWhoRules g) :
    CouldEverTipIt g := let ⟨w, h⟩ := say; ⟨w, fun p b => absurd b (by simp [open_minds p]), h⟩

/-- A bad ruler would go and word would get out, so "nothing would remove them" doesn't apply. -/
theorem not_first {n : Nat} {g : Regime n} (safe : ABadRulerWouldGo g) (heard : WordWouldGetOut g) :
    ¬ (¬ ABadRulerWouldGo g ∨ ¬ WordWouldGetOut g) := fun h => h.elim (· safe) (· heard)

theorem no_complaint (s : Settings) {n : Nat} {g : Regime n} (safe : ABadRulerWouldGo g) (heard : WordWouldGetOut g)
    (say : HasASayInWhoRules g) (open_minds : ∀ p, g.alwaysBacks p = false) :
    ¬ (sayComplaints s).complaintAboutHavingNoSay g := fun h => by
  rcases h with h | ⟨_, h | h | h⟩
  · exact not_first safe heard h
  · exact h.1 say
  · exact h.2 say
  · exact h.2.2 (could_tip open_minds say)

theorem vote_them_out (s : Settings) : CanVoteThemOut (sayComplaints s) := no_complaint s most_go word_gets_out_by_default can_vote fun _ => rfl

theorem elected_is_safe : ABadRulerWouldGo electedCouncil := fun _ h => .inr (decide_eq_true (by omega))

theorem elected_gives_a_say : HasASayInWhoRules electedCouncil := ⟨fun p => decide (2 ≤ p.val), .inr my_vote_decides⟩

theorem elected (s : Settings) : ElectedCouncil (sayComplaints s) := no_complaint s elected_is_safe (by decide) elected_gives_a_say fun _ => rfl

/-- Three people who always back the ruler leave the other two with votes that can't tip anything. -/
theorem outvoted_cant_tip : ¬ CouldEverTipIt alwaysOutvoted := fun ⟨w, backs, h⟩ => by
  have key : ∀ w : Fin 5 → Bool, (∀ p : Fin 5, decide (p.val < 3) = true → w p = false) →
      mostCanRemoveThem w = mostCanRemoveThem (fun q => if q = 4 then !(w q) else w q) := each_way (by decide)
  exact h.elim (fun h => h (key w backs)) fun h => h rfl

theorem outvoted_has_a_vote : HasASayInWhoRules alwaysOutvoted := ⟨fun p => decide (2 ≤ p.val), .inl my_vote_decides⟩

theorem outvoted_would_go : ABadRulerWouldGo alwaysOutvoted := fun _ h => .inl (decide_eq_true (by omega))

theorem refused (s : Settings) : RefusedTheVote (sayComplaints s) := .inr ⟨rfl, .inl ⟨not_asked, others_are⟩⟩

theorem nobody_would_hear (s : Settings) : NobodyWouldHear (sayComplaints s) := .inl (.inr (by decide))

theorem tourist (s : Settings) : Tourist (sayComplaints s) := fun h =>
  h.elim (fun h => not_first (some_are_enough _ _) word_gets_out_by_default h) fun h => absurd (show true = false from h.1) (by decide)

theorem young_open : (∃ s, TooYoungToVote (sayComplaints s)) ∧ ∃ s, ¬ TooYoungToVote (sayComplaints s) :=
  ⟨⟨Settings.none, .inr ⟨rfl, .inl ⟨not_asked, others_are⟩⟩⟩, ⟨(Settings.none.set youthIsAReason 1), fun h =>
    h.elim (fun h => not_first (some_are_enough _ _) word_gets_out_by_default h) fun h => absurd h.1 (by decide)⟩⟩

theorem price_open : (∃ s, VoteAtAPrice (sayComplaints s)) ∧ ∃ s, ¬ VoteAtAPrice (sayComplaints s) :=
  ⟨⟨Settings.none, .inr ⟨rfl, .inl ⟨not_asked, others_are⟩⟩⟩, ⟨(Settings.none.set priceIsAReason 1), fun h =>
    h.elim (fun h => not_first (some_are_enough _ _) word_gets_out_by_default h) fun h => absurd h.1 (by decide)⟩⟩

theorem on_time_open : (∃ s, GovernorsGoOnTime (sayComplaints s)) ∧ ∃ s, ¬ GovernorsGoOnTime (sayComplaints s) :=
  ⟨⟨(Settings.none.set sayMattersInItself 1), .inr ⟨rfl, .inr (.inl ⟨rfl, nobody_asked 4⟩)⟩⟩, ⟨Settings.none, fun h => by
    rcases h with h | ⟨_, h | h | h⟩
    · exact not_first (fun _ _ => .inl rfl) word_gets_out_by_default h
    · exact h.2.elim nobody_asked
    · exact absurd h.1 (by decide)
    · exact nobody_asked 4 h.2.1⟩⟩

theorem outvoted (s : Settings) : AlwaysOutvoted (sayComplaints s) :=
  .inr ⟨rfl, .inr (.inr ⟨rfl, outvoted_has_a_vote, outvoted_cant_tip⟩)⟩

end Governing

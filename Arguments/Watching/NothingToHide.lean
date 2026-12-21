import Arguments.Core.Tools
import Arguments.Core.Record
import Arguments.Areas.Power.Claims

/-! "If you've got nothing to hide, being watched costs you nothing."

An argument from outside politics, brought in to see what the library already knows about it. The
case is an employer watching what someone does in their own affairs. (On the argument itself: Daniel
Solove, "'I've Got Nothing to Hide' and Other Misunderstandings of Privacy", 2007. This file isn't
an attempt to be faithful to Solove.)

At its best, the argument grants that the watcher has power and says it goes unused: the watcher
doesn't mind what I do, so I go on doing what I want. -/

namespace Watching
open Phrases Cases Ideas.Free Ideas.Wanting Ideas.Rebuilt Power

/-! ## The model

Person 0 watches and I'm person 1. There's one thing I'd like to do, and it's my own business. The
watcher can make me pay up to `price` for doing it, but only if they see it. I do it anyway if it's
worth more to me than that. -/

/-- `w 0` is whether the watcher is fine with it, `w 1` whether I want to do it. -/
def watched (sees : Bool) (price worth : Nat) : Situation 2 Unit :=
  ⟨fun w i => w 1 i && (w 0 i || !sees || decide (price < worth)), fun _ _ => true, 1, fun _ => .mine⟩

/-! ## The fact is granted -/

/-- Nothing to hide: the watcher doesn't mind, so I get my way, however much they could do. -/
theorem nothing_to_hide (sees : Bool) (price worth : Nat) :
    GetsTheirWayInTheirOwnAffairs (watched sees price worth) := fun _ _ => rfl

/-! ## The principle: read one way, it breaks what we already hold -/

/-- Power that isn't used against you is no complaint: if you get your way in your own affairs,
you have nothing to object to. -/
@[contested] def UnusedPowerIsNoComplaint (c : Power.World) : Prop :=
  ∀ {n : Nat} {I : Type} (l : Life n I) (price : Nat),
    GetsTheirWayInTheirOwnAffairs l.situation → ¬ c.complaintAboutPower l price

/-- With it, the argument works. -/
theorem follows (c : Power.World) (unused : UnusedPowerIsNoComplaint c) (sees : Bool)
    (price worth : Nat) : ¬ c.complaintAboutPower ⟨watched sees price worth, raised⟩ price :=
  unused _ _ (nothing_to_hide sees price worth)

/-- But the kind owner's slave also gets their way, so it says the slave has no complaint. -/
@[clash] theorem unused_power_excuses_the_kind_owner (c : Power.World)
    (unused : UnusedPowerIsNoComplaint c) (slave : KindOwnersSlave c) : False :=
  unused _ _ left_alone_frees_the_slave (slave (c.bearable + 1) (Nat.lt_succ_self _))

/-- And so does someone whose wants were planted. -/
@[clash] theorem unused_power_excuses_the_puppeteer (c : Power.World)
    (unused : UnusedPowerIsNoComplaint c) (planted : PlantedWants c) : False :=
  unused happyPuppet 0 (lost_the_vote_secure _) (planted 0)

/-! ## Read another way, it fits -/

/-- If nobody *could* interfere in your own affairs, and nobody can steer what you want, you have
no complaint. -/
@[claim] def NoPowerNoComplaint (c : Power.World) : Prop :=
  ∀ {n : Nat} {I : Type} (l : Life n I) (price : Nat),
    NobodyCouldInterfere l.situation → NobodyCanSteer l.mind → ¬ c.complaintAboutPower l price

/-- What it takes for the watcher to have no power: they don't see, or can't make me pay enough
to stop me. -/
theorem when_nobody_could_interfere (sees : Bool) (price worth : Nat) :
    NobodyCouldInterfere (watched sees price worth) ↔ sees = false ∨ price < worth := by
  constructor
  · intro h
    have := h (fun p _ => decide (p = 1)) () rfl
    cases sees <;> simp_all [watched]
  · intro h w i _
    rcases h with rfl | h <;> simp [watched, *]

/-- When they see and can make me pay enough, one person can stop me alone. -/
theorem watching_plus_a_penalty (price worth : Nat) (enough : worth ≤ price) :
    CanOverrideAlone (watched true price worth) 0 := by
  refine ⟨by simp [watched], fun p _ => decide (p = 1), (), rfl, ?_, ?_⟩
  · intro q hq
    have : ∀ q : Fin 2, q ≠ 0 → decide (q = 1) = decide ((1 : Fin 2) = 1) := by decide
    exact this q hq
  · simp [watched, Nat.not_lt.mpr enough]

/-- So watching isn't the harm by itself, and neither is the penalty. The same watcher with the same
penalty, once they can't see, leaves no complaint; once they can, there is one, though nothing they
do has changed. (Solove's reply to the argument, that the harm is in the power and not in what's
revealed, comes out as a theorem here.) -/
theorem seeing_makes_the_difference (c : Power.World) (noPower : NoPowerNoComplaint c)
    (power : UnstoppablePower c) (price worth : Nat) (heavy : c.bearable < price)
    (enough : worth ≤ price) :
    ¬ c.complaintAboutPower ⟨watched false price worth, raised⟩ price ∧
    c.complaintAboutPower ⟨watched true price worth, raised⟩ price :=
  ⟨noPower _ _ ((when_nobody_could_interfere _ _ _).mpr (.inl rfl)) raised_is_unsteered,
   power _ _ heavy ((unstopped_iff_overridden _).mpr ⟨0, watching_plus_a_penalty price worth enough⟩)⟩

/-- "You can always quit" is a claim about the price: if leaving is cheap enough, they have no
power over you, and it's a good answer. -/
theorem you_can_always_quit (c : Power.World) (noPower : NoPowerNoComplaint c) (price worth : Nat)
    (cheap : price < worth) : ¬ c.complaintAboutPower ⟨watched true price worth, raised⟩ price :=
  noPower _ _ ((when_nobody_could_interfere _ _ _).mpr (.inr cheap)) raised_is_unsteered

/-! ## What it breaks: the older arguments never asked about the price -/

/-- A friend would frown at something I barely care about, and that's all it takes to stop me. CLEAR:
nothing to complain of. -/
@[clear_case] def aFrown : Life 2 Unit := ⟨watched true 1 1, raised⟩

/-- A friend who'd frown at something I barely care about is no complaint. -/
@[claim] def FriendsFrown (c : Power.World) : Prop :=
  ¬ c.complaintAboutPower aFrown 1

/-- Madison's claim, as first stated, makes every friend who can frown a tyrant. -/
@[clash] theorem any_power_makes_friends_tyrants (c : Power.World) (any : AnyUnstoppablePower c)
    (frown : FriendsFrown c) : False :=
  frown (any _ _ ((unstopped_iff_overridden _).mpr ⟨0, watching_plus_a_penalty 1 1 (Nat.le_refl _)⟩))

/-- And the definition of "free" we ended up with in `Rebuilt.lean` fails the same way: it says a
friend's frown makes me unfree. -/
theorem rebuilt_definition_fails_too (l : Life 2 Unit) (h : l.situation = watched true 1 1) :
    ¬ LeftAloneUnlessAtLeast l.situation 2 := by
  rw [h]; exact overridden_is_unguarded _ 0 (watching_plus_a_penalty 1 1 (Nat.le_refl _))

/-- The reason runs deep. A friend's frown and the threat of losing my job are the *same*
situation in that model, so no definition written in it could tell them apart. It records who can
stop me and never what stopping me costs. -/
theorem a_frown_looks_like_a_firing : watched true 1 1 = watched true 1000 1000 := by
  unfold watched; simp

/-! ## Where it goes next: back to the line -/

/-- The employer's best reply isn't "nothing to hide". It's "this isn't your own affair, it's our
laptop". Nobody interferes with what was never yours, so if that's right there's no complaint.
Same place `Free.lean` and `Edges.lean` ended up. -/
theorem its_our_laptop (c : Power.World) (noPower : NoPowerNoComplaint c) (price worth : Nat) :
    ¬ c.complaintAboutPower ⟨⟨(watched true price worth).rule, fun _ _ => true, 1, fun _ => .theirs⟩,
      raised⟩ price :=
  noPower _ _ (empty_line_frees_everyone _ _ _) raised_is_unsteered

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"If you've nothing to hide, being watched costs you nothing\""
  area := `Areas.power
  source := some {
    author := "Daniel J. Solove"
    title := "'I've Got Nothing to Hide' and Other Misunderstandings of Privacy"
    date := "2007" }
  question := "If the watcher doesn't mind what you do, have you anything to object to?"
  says := "The watcher has power and doesn't use it, so you go on doing what you want and nothing is lost."
  steps := [
    { verdict := .follows, by_ := ``nothing_to_hide,
      says := "Granted: if the watcher doesn't mind, you get your way." },
    { verdict := .fails, by_ := ``unused_power_excuses_the_kind_owner,
      says := "But \"unused power is no complaint\" says a kind owner's slave has none." },
    { verdict := .splits, by_ := ``seeing_makes_the_difference,
      says := "The harm isn't the watching or the penalty alone. It's that together they let one person stop you." },
    { verdict := .follows, by_ := ``you_can_always_quit,
      says := "\"You can always quit\" is a good answer if quitting is cheap." },
    { verdict := .breaks, by_ := ``any_power_makes_friends_tyrants,
      says := "A friend's frown breaks an older claim: that any power nobody can stop is a wrong." },
    { verdict := .breaks, by_ := ``rebuilt_definition_fails_too,
      says := "It breaks the rebuilt definition of \"free\" the same way." }]
  opponent := "It isn't your own affair in the first place. It's our laptop."
  endings := [
    .value "How much may others be able to make you pay before it counts?",
    .meaning "What makes something your own affair?",
    .model "Being watched may also change what you want. That isn't modelled."]
  adds := [`Power.UnstoppablePower]
  stage := .dug

end Watching

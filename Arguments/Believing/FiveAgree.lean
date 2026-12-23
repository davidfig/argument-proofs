import Arguments.Believing.SecondOpinion

/-! "Five of them checked it and all five agreed, so it's almost certain."

Say five AI reviewers all pass a piece of work. `SecondOpinion.lean` settled what a second voice adds. For two,
it's enough to know how good each is and how often they go wrong together. This asks whether that's enough for
five.

It isn't, and that's known. Kaniovski ("Aggregation of correlated votes and Condorcet's Jury Theorem", 2010)
shows that how good each juror is and how alike each pair is don't settle how good a jury is. -/

namespace Believing.FiveAgree
open Phrases Cases Evidence

/-! ## Five reviewers

Each is right nine times in ten, whether the work is good or not. The work is as likely to be good as not, so
there are 60 ways for each. Any two of them are wrong together 3 times in 60, where chance would make it 0.6. -/

/-- In 3 of 60 ways everyone is wrong, and each is wrong in 3 more by themselves. -/
def allTogether (p : Fin 5) (i : Nat) : Bool := i < 3 || (3 + 3 * p.val ≤ i && i < 6 + 3 * p.val)

/-- In 5 of 60 ways everyone but one of them is wrong, a different one each time, and each is wrong in 2 more by
themselves. -/
def allButOne (p : Fin 5) (i : Nat) : Bool := (i < 5 && i != p.val) || (5 + 2 * p.val ≤ i && i < 7 + 2 * p.val)

/-- You hear that the work is good from everyone in `group`. When it's bad, they pass it by mistake all together,
or always with one holding out. When it's good, they're wrong all together either way. -/
def reviewers (oneHoldsOut : Bool) (group : Fin 5 → Bool) : Hearing 5 120 where
  isSo w := w.val < 60
  says p w := yesOrNo (if w.val < 60 then !allTogether p w.val
    else if oneHoldsOut then allButOne p (w.val - 60) else allTogether p (w.val - 60))
  now p := if group p then some .saysSo else none
  actual := 59

def allFive : Fin 5 → Bool := fun _ => true
def justOne (p : Fin 5) : Fin 5 → Bool := fun q => q == p
def justTwo (p q : Fin 5) : Fin 5 → Bool := fun r => r == p || r == q

/-- One reviewer passing it takes even odds to 54 to 6, which is 9 to 1, in both groups. -/
theorem each_is_as_good : ∀ held p, fitAfter (reviewers held (justOne p)) (reviewers held (justOne p)).says true = 54 ∧
    fitAfter (reviewers held (justOne p)) (reviewers held (justOne p)).says false = 6 := by decide +kernel

/-- Any two passing it takes even odds to 51 to 3, which is 17 to 1, in both groups. So nothing you could learn
by looking at them one at a time or two at a time tells the groups apart. -/
theorem every_pair_is_alike : ∀ held p q, p ≠ q →
    fitAfter (reviewers held (justTwo p q)) (reviewers held (justTwo p q)).says true = 51 ∧
    fitAfter (reviewers held (justTwo p q)) (reviewers held (justTwo p q)).says false = 3 := by decide +kernel

/-! ## All five pass it -/

/-- In one group, all five passing it takes even odds to 42 to 3, which is 14 to 1. If nothing linked them but the
truth it would be 59,049 to 1. -/
theorem five_who_fail_together :
    fitAfter (reviewers false allFive) (reviewers false allFive).says true = 42 ∧
    fitAfter (reviewers false allFive) (reviewers false allFive).says false = 3 := by decide +kernel

/-- In the other, all five never pass bad work, so their all passing it settles it. -/
theorem five_where_one_holds_out :
    fitAfter (reviewers true allFive) (reviewers true allFive).says true = 42 ∧
    fitAfter (reviewers true allFive) (reviewers true allFive).says false = 0 := by decide +kernel

/-- So how good each is, and how alike each pair is, don't settle what all five agreeing is worth. The two groups
match on every reviewer and every pair (`p` and `q` may be the same person), whether the work is good or bad. In
one, five passing it is no better than 14 to 1. In the other it beats any odds you name. -/
theorem pairs_dont_settle_five :
    (∀ p q so, fitAfter (reviewers false (justTwo p q)) (reviewers false (justTwo p q)).says so =
      fitAfter (reviewers true (justTwo p q)) (reviewers true (justTwo p q)).says so) ∧
    ¬ TimesLikelierThanNot 14 (reviewers false allFive) ∧ ∀ t, TimesLikelierThanNot t (reviewers true allFive) := by
  refine ⟨by decide +kernel, by unfold TimesLikelierThanNot; decide +kernel, fun t => ?_⟩
  unfold TimesLikelierThanNot
  rw [five_where_one_holds_out.1, five_where_one_holds_out.2]; omega

/-- Where they fail together, all five passing it is a weaker reason than only knowing that two did. Whenever
those two are both wrong about bad work, so are the other three, so they never catch what the two missed. And
sometimes they fail good work. -/
theorem five_can_be_worth_less_than_two :
    fitAfter (reviewers false allFive) (reviewers false allFive).says true *
      fitAfter (reviewers false (justTwo 0 1)) (reviewers false (justTwo 0 1)).says false <
    fitAfter (reviewers false (justTwo 0 1)) (reviewers false (justTwo 0 1)).says true *
      fitAfter (reviewers false allFive) (reviewers false allFive).says false := by decide +kernel

/-! ## How little it could be worth -/

/-- For any five people, over any list of occasions: a bound from how often each is wrong and how often each two
are wrong together, on how often nobody is. -/
theorem nobody_wrong_at_least {α : Type} (a b c d e : α → Bool) (l : List α) :
    5 * l.length + 2 * (l.countP (fun w => a w && b w) + l.countP (fun w => a w && c w) +
      l.countP (fun w => a w && d w) + l.countP (fun w => a w && e w) + l.countP (fun w => b w && c w) +
      l.countP (fun w => b w && d w) + l.countP (fun w => b w && e w) + l.countP (fun w => c w && d w) +
      l.countP (fun w => c w && e w) + l.countP (fun w => d w && e w)) ≤
    5 * (l.countP a + l.countP b + l.countP c + l.countP d + l.countP e) +
      5 * l.countP (fun w => !(a w || b w || c w || d w || e w)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, List.length_cons]
    generalize l.countP (fun w => !(a w || b w || c w || d w || e w)) = nobody at ih ⊢
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> simp <;> omega

/-- Take any five reviewers who are each wrong 6 times in 60 on good work and on bad work, and any two of whom are
wrong together 3 times in 60 on each. From even odds, all five passing it is worth at least 14 to 1. -/
theorem fourteen_is_the_least (onGood onBad : Fin 5 → Fin 60 → Bool)
    (good : ∀ p, count (onGood p) = 6) (goodPairs : ∀ p q, p ≠ q → count (fun w => onGood p w && onGood q w) = 3)
    (badPairs : ∀ p q, p ≠ q → count (fun w => onBad p w && onBad q w) = 3) :
    14 * count (fun w => onBad 0 w && onBad 1 w && onBad 2 w && onBad 3 w && onBad 4 w) ≤
      count (fun w => !(onGood 0 w || onGood 1 w || onGood 2 w || onGood 3 w || onGood 4 w)) := by
  have bound := nobody_wrong_at_least (onGood 0) (onGood 1) (onGood 2) (onGood 3) (onGood 4) (List.finRange 60)
  have few : count (fun w => onBad 0 w && onBad 1 w && onBad 2 w && onBad 3 w && onBad 4 w) ≤
      count (fun w => onBad 0 w && onBad 1 w) := by
    unfold count
    exact List.countP_mono_left fun w _ h => by simp_all
  have two := badPairs 0 1 (by decide)
  have g := good; have q := goodPairs
  unfold count at *
  have := g 0; have := g 1; have := g 2; have := g 3; have := g 4
  have := q 0 1 (by decide); have := q 0 2 (by decide); have := q 0 3 (by decide); have := q 0 4 (by decide)
  have := q 1 2 (by decide); have := q 1 3 (by decide); have := q 1 4 (by decide); have := q 2 3 (by decide)
  have := q 2 4 (by decide); have := q 3 4 (by decide)
  simp only [List.length_finRange] at bound
  omega

/-! ## The record -/

@[argument] def record : Argument where
  title := "\"All five of them agreed, so it's almost certain\""
  area := `Areas.evidence
  partOf := some `Believing.SecondOpinion.record
  source := some {
    author := "Serguei Kaniovski"
    title := "Aggregation of correlated votes and Condorcet's Jury Theorem"
    date := "2010"
    url := "https://link.springer.com/article/10.1007/s11238-008-9120-4" }
  question := "Five reviewers all pass the same work. How much reason is that to believe it's good?"
  says := "Each of them is right nine times in ten, so all five being wrong is next to impossible."
  steps := [
    { verdict := .follows, by_ := ``each_is_as_good,
      says := "Start from even odds. One reviewer who's right nine times in ten, on good work and on bad work alike, takes them to 9 to 1." },
    { verdict := .follows, by_ := ``every_pair_is_alike,
      says := "If any two are wrong together 3 times in 60, on good work and on bad work alike, two passing it is worth 17 to 1, and not the 81 to 1 it would be if nothing linked them." },
    { verdict := .fails, by_ := ``pairs_dont_settle_five,
      says := "But for five, knowing how good each is and how alike each pair is isn't enough. All five passing it can be worth 14 to 1, or settle the matter." },
    { verdict := .follows, by_ := ``fourteen_is_the_least,
      says := "It can't be worth less than 14 to 1, for any five like that." },
    { verdict := .splits, by_ := ``five_can_be_worth_less_than_two,
      says := "All five agreeing can be a weaker reason than hearing only that two did: 14 to 1 against 17 to 1." }]
  opponent := "Real reviewers aren't wrong together in so neat a pattern. If some work is just harder than other work, five agreeing is better than two: about 41 to 1 with these same figures, in one common model of that. (Worked out outside Lean.)"
  endings := [
    .proved "How good each is and how alike each pair is don't settle what five agreeing is worth. For these figures it's at least 14 to 1, with no upper limit.",
    .fact "How often do all five pass bad work, and how often do all five pass good work? It takes both counts. In one study, when nine AI judges all agreed they were right 90.9% of the time (Kohli, \"Nine Judges, Two Effective Votes\", 2026, https://arxiv.org/abs/2605.29800). That's how often they were right on that mix of questions, so it can't be set beside 14 to 1.",
    .model "The odds here start even. If one piece of work in ten is good, all five passing it at 14 to 1 leaves it only about 61% likely to be good.",
    .model "The five answer the same question once. Reviewers who talk to each other, or see each other's answers, aren't covered."]
  stage := .challenged

end Believing.FiveAgree

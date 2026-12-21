import Arguments.Core.Tools
import Arguments.Core.Record

/-! Under "free people disagree" and "disagreement breeds faction". -/

namespace Federalist10.Deeper.Disagreement

/-- Madison's reason is that reason is fallible. It isn't needed. If people judge only by what
they've seen, and what two of them have seen points different ways, they disagree even if both
reason perfectly. -/
theorem seeing_differently_is_enough (Person Evidence Opinion : Type)
    (seen : Person → Evidence) (pointsTo : Evidence → Opinion) (opinion : Person → Opinion)
    (reason_perfectly : ∀ p, opinion p = pointsTo (seen p)) (ann ben : Person)
    (seen_different_things : pointsTo (seen ann) ≠ pointsTo (seen ben)) :
    opinion ann ≠ opinion ben := by
  rw [reason_perfectly, reason_perfectly]
  exact seen_different_things

structure Politics where
  Question : Type
  disagree : Question → Prop
  /-- One answer is imposed on everyone, rather than each person choosing. -/
  decidedForAll : Question → Prop

/-- Disagreement gives people a reason to fight for power only where one answer binds everyone. -/
def WorthFightingOver (p : Politics) := ∃ q, p.disagree q ∧ p.decidedForAll q

/-- A cure missing from Madison's two: leave questions to each person. Everyone can disagree about
everything, and there's still nothing to win by capturing the government. -/
theorem leaving_questions_to_people :
    ∃ p : Politics, (∃ q, p.disagree q) ∧ (∀ q, p.disagree q) ∧ ¬ WorthFightingOver p :=
  ⟨⟨Unit, fun _ => True, fun _ => False⟩, ⟨(), trivial⟩, fun _ => trivial, fun ⟨_, _, no⟩ => no⟩

/-- It's only a partial cure. If some disputed question has to be decided for everyone, such as
taxes or what counts as property, there's still something to fight over. -/
theorem some_questions_must_be_shared (p : Politics) (taxes : p.Question)
    (disputed : p.disagree taxes) (one_answer : p.decidedForAll taxes) : WorthFightingOver p :=
  ⟨taxes, disputed, one_answer⟩

/-! ## The record -/

@[argument] def record : Argument where
  title := "Why people disagree, and when it matters"
  area := `Areas.government
  partOf := some `Federalist10.Deeper.factsRecord
  question := "Would perfect reasoners still disagree? And is disagreement always worth fighting over?"
  says := "People who've seen different things disagree even if they reason perfectly. But it's worth fighting over only where one answer binds everyone."
  steps := [
    { verdict := .follows, by_ := ``seeing_differently_is_enough,
      says := "Seeing different things is enough for disagreement." },
    { verdict := .follows, by_ := ``leaving_questions_to_people,
      says := "Leave a question to each person and there's nothing to win." },
    { verdict := .fails, by_ := ``some_questions_must_be_shared,
      says := "That can't cover everything: some disputed questions need one answer." }]
  opponent := "Many private choices land on other people, so few questions can really be left to each person."
  endings := [
    .value "Which questions need one answer for everyone?"]

end Federalist10.Deeper.Disagreement

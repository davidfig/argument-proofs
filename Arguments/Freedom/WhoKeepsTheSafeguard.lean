import Arguments.Freedom.WhoComesNext

/-! A council that can remove a bad governor.

The library's owner said the council has the same problem as the governor: it can work with a bad one. And
they said its size doesn't matter, because that runs into the problem of majorities and minorities again. -/

namespace WhoKeepsTheSafeguard
open Phrases Cases Governing

theorem apart {α : Type} (a b c : α → Bool) (both : ∀ x, a x = true → b x = false)
    (ina : ∀ x, a x = true → c x = true) (inb : ∀ x, b x = true → c x = true) :
    ∀ l : List α, l.countP a + l.countP b ≤ l.countP c
  | [] => by simp
  | x :: l => by
    have ih := apart a b c both ina inb l
    have h1 := both x; have h2 := ina x; have h3 := inb x
    simp only [List.countP_cons]
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;> simp_all <;> omega

/-- If half the council is on the ruler's side, the ruler stays, though everyone else in the country objects.
It doesn't matter how big the council is. -/
theorem half_the_council_keeps_them {n : Nat} (council friends w : Fin n → Bool)
    (half : count council ≤ 2 * count fun p => friends p && council p)
    (loyal : ∀ p, friends p = true → w p = false) : councilDecides council w = false := by
  have := apart (fun p => friends p && council p) (fun p => w p && council p) council
    (fun p h => by have := loyal p; simp_all) (fun p h => by simp_all) (fun p h => by simp_all) (List.finRange n)
  unfold councilDecides
  unfold count at *
  exact decide_eq_false (by omega)

/-- A vote is the council that everyone is on. -/
theorem a_vote_is_the_biggest_council : councilDecides (fun _ : Fin 5 => true) = mostCanRemoveThem := by
  funext w
  have : count (fun _ : Fin 5 => true) = 5 := by decide
  simp [councilDecides, mostCanRemoveThem, this]

/-- So a vote has the same problem. If half the voters are on the ruler's side, the rest can all object and the
ruler stays. -/
theorem half_the_voters_keep_them (friends w : Fin 5 → Bool) (half : 5 ≤ 2 * count friends)
    (loyal : ∀ p, friends p = true → w p = false) : mostCanRemoveThem w = false := by
  rw [← a_vote_is_the_biggest_council]
  have five : count (fun _ : Fin 5 => true) = 5 := by decide
  exact half_the_council_keeps_them _ friends w (by simpa [five] using half) loyal

/-- What a vote changes: the voter's objection can count, and nobody off the council can say that. -/
theorem but_a_voter_can_count : HasASayInWhoRules badlyRuledButCanVote ∧ ¬ HasASayInWhoRules protectedByACouncil :=
  ⟨can_vote, off_the_council _ _ _ _ (by decide)⟩

/-- Size does change how safe people are. On a council of two out of five, one friend can keep a bad ruler in. On
a council of three out of five, one friend can't. Whoever is off either council still has no say. -/
theorem size_helps_safety_only : ¬ ABadRulerWouldGo protectedByACouncil ∧
    ABadRulerWouldGo (.of (councilDecides fun p : Fin 5 => decide (p.val < 3)) false 4 .noExcuse) ∧
    ¬ HasASayInWhoRules (.of (councilDecides fun p : Fin 5 => decide (p.val < 3)) false 4 .noExcuse) :=
  ⟨fun h => absurd (h (fun p => decide (1 ≤ p.val)) (by decide)) (by decide),
   fun w h => .inl (each_way (P := fun w => 3 * 5 ≤ 4 * count w →
     councilDecides (fun p : Fin 5 => decide (p.val < 3)) w = true) (by decide) w h),
   off_the_council _ _ _ _ (by decide)⟩

/-- A council people can vote out isn't like one they can't. The two here have the same members and the same
power over the ruler. The first version couldn't tell them apart, and gave every voter outside a parliament a
complaint. -/
theorem an_elected_council_is_different : electedCouncil.removed = protectedByACouncil.removed ∧
    HasASayInWhoRules electedCouncil ∧ ¬ HasASayInWhoRules protectedByACouncil :=
  ⟨rfl, elected_gives_a_say, off_the_council _ _ _ _ (by decide)⟩

/-- Two people whom the other three always outvote have votes, and nothing they do with them can matter. -/
theorem a_vote_that_never_wins : HasASayInWhoRules alwaysOutvoted ∧ ¬ CouldEverTipIt alwaysOutvoted :=
  ⟨outvoted_has_a_vote, outvoted_cant_tip⟩

@[argument] def record : Argument where
  title := "Who keeps the safeguard?"
  area := `Areas.governing
  partOf := some `WhoComesNext.record
  question := "If a council can remove a bad governor, are people safe without a say of their own?"
  says := "Not if they can't replace the council. It can side with the governor, and whoever is kept off it has no say, however big it is. Voting the council in answers that for most people, but not for a minority that can never win."
  steps := [
    { verdict := .breaks, by_ := ``half_the_council_keeps_them,
      says := "If half the council backs a bad governor, the governor stays, though everyone else objects. That's true of a council of any size." },
    { verdict := .splits, by_ := ``size_helps_safety_only,
      says := "A bigger council is safer, because a bad governor has to win over more people. But it doesn't give a say to anyone left off it." },
    { verdict := .fails, by_ := ``Governing.no_council_is_big_enough,
      says := "So no size is big enough for the people who are kept off it and can't replace it." },
    { verdict := .breaks, by_ := ``an_elected_council_is_different,
      says := "Being able to vote the council out changes that. The first version missed it, and would have condemned every parliament." },
    { verdict := .follows, by_ := ``a_vote_is_the_biggest_council,
      says := "A vote is the council that everyone is on." },
    { verdict := .follows, by_ := ``half_the_voters_keep_them,
      says := "So if half the voters back a bad ruler, the rest can't remove them either. It's the majority and the minority again." },
    { verdict := .splits, by_ := ``a_vote_that_never_wins,
      says := "If the same people back the ruler whatever happens, the rest can vote and never win. That's a say on paper only." }]
  opponent := "Judges nobody elected have protected minorities that voters wouldn't. A council that doesn't answer to the majority may be the only one that can stand up to it."
  endings := [
    .fact "Will the same people really back the ruler whatever happens? If they could be persuaded, losing isn't the same as never winning.",
    .value "How many people should a bad ruler have to win over before we call the rest unlucky, and not unprotected?",
    .fact "Are a few council members easier to win over than half a country? They can be bought or threatened one by one, but voters can be fooled together.",
    .model "The council here only removes rulers. What a ruler may do to people while in charge is a separate question, in Answering.record.",
    .model "Two councils that can each remove the other can't be described yet."]
  adds := [`Cases.protectedByACouncil, `Cases.electedCouncil, `Cases.alwaysOutvoted, `Phrases.CouldEverTipIt]
  stage := .challenged

end WhoKeepsTheSafeguard

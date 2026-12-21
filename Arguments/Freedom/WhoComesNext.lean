import Arguments.Areas.Governing.Table
import Arguments.Areas.Power.Table
import Arguments.Areas.Power.Ledger
import Arguments.Freedom.Say

/-! A good governor whom nobody can remove.

It started from a case in `experiments/solutions`: an island with a hereditary governor, fair courts and
happy people. The library's owner said happiness isn't the test. The trouble is what happens when the
son takes over. -/

namespace WhoComesNext
open Phrases Cases Governing

/-- The father's island and the son's differ only in how the ruler behaves. Nobody's power changed. -/
theorem same_power_father_and_son :
    goodHereditaryGovernor.removed = theBadSon.removed ∧ RuledWellNow goodHereditaryGovernor ∧ ¬ RuledWellNow theBadSon :=
  ⟨rfl, rfl, by unfold RuledWellNow; decide⟩

/-! ### Is it really the kind owner again?

Only if a ruler nothing can stop can reach your own affairs. That's a premise, and someone could deny it: the
island has fair courts. The reply is that nothing stops the next governor from closing them. -/

/-- Seen as a situation between two people, the ruler and you: what the ruler wants for your life happens,
unless a bad ruler would be removed. This is the premise. -/
def betweenTheTwoOfYou {n : Nat} (g : Regime n) (wouldGo : Bool) : Situation 2 Unit :=
  ⟨fun w i => if wouldGo then w 1 i else w 0 i, fun _ _ => g.badlyNow == false, 1, fun _ => .mine⟩

/-- Given the premise, a ruler nothing can stop has the power over you that an owner has. The library already
held that this is a wrong whether or not it's used, so good rule doesn't excuse it. -/
theorem an_unstoppable_ruler_is_an_owner {n : Nat} (g : Regime n) (k : Power.Knobs) (price : Nat)
    (heavy : (Power.worlds k).bearable < price) :
    (Power.worlds k).complaintAboutPower ⟨betweenTheTwoOfYou g false, raised⟩ price :=
  Power.power k _ price heavy ((Power.unstopped_iff_overridden _).mpr
    ⟨0, show (0 : Fin 2) ≠ 1 by decide, fun p _ => p == 1, (), rfl, fun q h => by
      match q with
      | 0 => exact absurd rfl h
      | 1 => rfl, by show ((0 : Fin 2) == 1) ≠ ((1 : Fin 2) == 1); decide⟩)

/-- What everyone objecting would do isn't enough to go by. This ruler goes if every person objects, and one
friend keeps them in. The first version of the safeguard let this pass. -/
theorem removable_on_paper : badRulerWithOneFriend.removed (fun _ => true) = true ∧
    ¬ ABadRulerWouldGo badRulerWithOneFriend := ⟨by decide, one_friend_keeps_them⟩

/-- A safeguard doesn't have to be a vote. If every governor goes after a year, people are rid of a bad one, and
nobody was asked. -/
theorem a_safeguard_without_a_say : ABadRulerWouldGo governorsGoOnTime ∧ ¬ HasASayInWhoRules governorsGoOnTime :=
  ⟨fun _ _ => .inl rfl, nobody_asked 4⟩

/-- And a safeguard others control leaves you out. Someone refused the vote lives where a bad ruler would go. -/
theorem safe_and_left_out : ABadRulerWouldGo refusedTheVote ∧ LeftOutOfASayOthersHave refusedTheVote :=
  ⟨some_are_enough _ _, not_asked, others_are⟩

@[argument] def record : Argument where
  title := "A good ruler nobody can remove"
  area := `Areas.governing
  partOf := some `Answering.record
  question := "If people are ruled well and most are content, is it a wrong that nothing could stop a bad ruler?"
  says := "Yes. How well they're ruled now doesn't say what happens when the son takes over. It isn't about who chose the ruler: one elected for life, with no way out, is the same."
  steps := [
    { verdict := .fails, by_ := ``Governing.good_rule_isnt_enough,
      says := "\"They're well governed\" isn't enough. It depends on who happens to be ruling." },
    { verdict := .follows, by_ := ``same_power_father_and_son,
      says := "The good father and the bad son have exactly the same power." },
    { verdict := .follows, by_ := ``an_unstoppable_ruler_is_an_owner,
      says := "If a ruler nothing can stop can reach your own life, it's the kind owner again, and the library already held that's a wrong even if it's never used." },
    { verdict := .breaks, by_ := ``removable_on_paper,
      says := "Being removable on paper isn't enough. The first version passed a ruler who goes only if everyone objects, so one friend could keep them in." },
    { verdict := .splits, by_ := ``a_safeguard_without_a_say,
      says := "Being safe from a bad ruler and having a say are two things. If every governor goes after a year, whatever anyone thinks, people have the first and not the second." },
    { verdict := .fails, by_ := ``Governing.safeguards_arent_enough,
      says := "Safeguards alone aren't enough when others have a say and you're refused one." },
    { verdict := .undecided, by_ := ``Governing.on_time_open,
      says := "If nobody has a say and every governor goes on time anyway, whether that's still a wrong is open." }]
  opponent := "Voters bring in bad rulers too, and sometimes ones who then can't be removed. A long line of good governors may be safer than an election."
  endings := [
    .value "Is a danger that hasn't happened already a wrong? Someone who judges a government by its results would say not yet.",
    .fact "Can a ruler nothing removes really reach your own life, when the courts are fair? It depends on whether they can change the courts.",
    .meaning "Which organizations does this cover? A worker has no vote on who runs a shop, and can leave more easily than leaving home.",
    .value "Is having a say worth something in itself, or only for what it prevents?",
    .meaning "Who decides that a ruler rules badly?",
    .model "Who picks the next ruler can't be said. A family that keeps the crown, but whose bad kings can be removed, looks the same as an election.",
    .model "How long people suffer before a bad ruler goes, and how likely a bad one is, can't be said yet."]
  adds := [`Cases.goodHereditaryGovernor, `Cases.theBadSon, `Cases.badRulerWithOneFriend, `Cases.visitorUnderTheBadSon,
    `Cases.badlyRuledButCanVote, `Cases.refusedTheVote,
    `Cases.touristWithNoVote, `Cases.tooYoungToVote, `Cases.voteAtAPrice, `Cases.governorsGoOnTime,
    `Phrases.RuledWellNow, `Phrases.ABadRulerWouldGo, `Phrases.HasASayInWhoRules, `Phrases.LeftOutOfASayOthersHave]
  stage := .challenged

end WhoComesNext

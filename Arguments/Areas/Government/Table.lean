import Arguments.Areas.Government.Phrases
import Arguments.Core.Record

/-! The three phrases for "faction" tried on the same movements.

* Madison's (`GroupThatAbuses`) is about who and what: people united by a shared passion or interest,
  against others' rights or the common good.
* `ProjectThatWrongs` is about what only: anything that wrongs people, whoever is behind it.
* `OrganizedInterest` is about who only: any organized group with an interest of its own. -/

namespace Cases

/-- A movement, as far as the phrases care. `united` is `none` where it isn't settled whether the people in it
are united and moved together, in Madison's sense. -/
structure Movement where
  organized : Bool
  united : Option Bool
  sharesPassion : Bool
  sharesInterest : Bool
  violatesRights : Bool
  harmsCommonGood : Bool

/-- A ring of landlords agree to evict tenants without the notice the law requires. A faction on every reading. -/
@[clear_case] def landlordRing : Movement := ⟨true, some true, false, true, true, false⟩
/-- A union strikes lawfully for better pay, and the factory owner loses money for a month. Organized, and
nobody's rights are violated: which answer is right depends only on which phrase is meant. -/
@[clear_case] def lawfulStrike : Movement := ⟨true, some true, false, true, false, false⟩
/-- One official takes bribes on his own to approve unsafe buildings. A wrong, but no group is behind it. -/
@[clear_case] def loneCorruptOfficial : Movement := ⟨false, some false, false, true, true, true⟩
/-- A panic: strangers each empty the shops out of the same fear, and medicine runs out for everyone. They
share a passion, but whether they're united by it is in dispute. -/
@[open_case] def scatteredPanic : Movement := ⟨false, none, true, false, false, true⟩

end Cases

namespace Government
open Phrases Cases

def wrongsSomeone (m : Movement) : Bool := m.violatesRights || m.harmsCommonGood

instance (m : Movement) : Decidable (ProjectThatWrongs (·.violatesRights = true) (·.harmsCommonGood = true) m) := by
  unfold ProjectThatWrongs; infer_instance
instance (m : Movement) : Decidable (OrganizedInterest (·.organized = true) (·.sharesInterest = true) m) := by
  unfold OrganizedInterest; infer_instance

/-- Madison's phrase, with `united` filled in: unknown where it's unsettled. -/
def madisons (m : Movement) : Option Bool :=
  m.united.map fun u => u && (m.sharesPassion || m.sharesInterest) && wrongsSomeone m

/-- That is Madison's phrase, wherever `united` is settled. -/
theorem madisons_is_the_phrase (m : Movement) (u : Bool) (h : m.united = some u) :
    madisons m = some true ↔ GroupThatAbuses (fun _ => u = true) (·.sharesPassion = true) (·.sharesInterest = true)
      (·.violatesRights = true) (·.harmsCommonGood = true) m := by
  obtain ⟨o, un, p, i, v, c⟩ := m
  cases h
  unfold madisons GroupThatAbuses wrongsSomeone
  cases u <;> cases p <;> cases i <;> cases v <;> cases c <;> simp

def movements : List (Lean.Name × Movement) :=
  [(``landlordRing, landlordRing), (``lawfulStrike, lawfulStrike), (``loneCorruptOfficial, loneCorruptOfficial),
   (``scatteredPanic, scatteredPanic)]

@[table] def factionTable : Table where
  cases := movements.map (·.1)
  rows := [
    (``GroupThatAbuses, matching @madisons_is_the_phrase (movements.map fun m => madisons m.2)),
    (``ProjectThatWrongs, movements.map fun m =>
      some (decide (ProjectThatWrongs (·.violatesRights = true) (·.harmsCommonGood = true) m.2))),
    (``OrganizedInterest, movements.map fun m =>
      some (decide (OrganizedInterest (·.organized = true) (·.sharesInterest = true) m.2)))]

/-- Each pair of phrases comes apart on a clear case. -/
theorem faction_readings_differ :
    madisons lawfulStrike = some false ∧ OrganizedInterest (·.organized = true) (·.sharesInterest = true) lawfulStrike ∧
    madisons loneCorruptOfficial = some false ∧
      ProjectThatWrongs (·.violatesRights = true) (·.harmsCommonGood = true) loneCorruptOfficial ∧
    ¬ ProjectThatWrongs (·.violatesRights = true) (·.harmsCommonGood = true) lawfulStrike := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩ <;> decide

end Government

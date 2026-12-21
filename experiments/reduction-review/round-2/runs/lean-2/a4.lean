-- all 12 successes had tech cofounder, yet if all 40 companies did, it carries no information
example : ∃ total tech succ : Nat, succ = 12 ∧ tech = total ∧ succ ≤ total := ⟨40,40,12,rfl,rfl,by decide⟩

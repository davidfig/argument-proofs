-- change in spending = rent rise + librarian - savings (savings already used for rent)
example (rent sav lib : Nat) (h1 : rent = 30000) (h2 : sav=30000) (h3 : lib=28000) : rent + lib - sav ≠ 0 ∧ (rent - sav) = 0 := by omega

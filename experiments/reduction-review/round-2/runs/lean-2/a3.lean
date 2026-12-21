-- net spending change = rent + librarian - savings(already used for rent) ; flat means 0
example (rent sav lib : Int) (h1 : rent = 30000) (h2 : sav = 30000) (h3 : lib = 28000) :
  rent + lib - sav ≠ 0 := by omega
-- savings counted once would need: rent + lib - 2*sav... not available

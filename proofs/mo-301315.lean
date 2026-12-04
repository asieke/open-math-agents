import OMAStatements.S_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  constructor
  · have divisors : Nat.divisors 9 = {1, 3, 9} := by decide +kernel
    have factors : Nat.primeFactors 9 = {3} := by decide +kernel
    have jacobiThree : jacobiSym 2 3 = -1 := by norm_num
    have jacobiNine : jacobiSym 2 9 = 1 := by norm_num
    simp [OMA.S_mo_301315.psi, divisors, factors, Finset.sum_insert,
      jacobiThree, jacobiNine]
  · decide +kernel

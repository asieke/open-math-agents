import OMAStatements.S_mo_280566

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  simpa [Nat.totient_prime_pow Nat.prime_two hν] using Nat.ModEq.pow_totient h

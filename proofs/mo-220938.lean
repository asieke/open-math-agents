import OMAStatements.S_mo_220938

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h : (n + 1) * catalan n = Nat.choose (2 * n) n := by
    simpa only [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom n
  exact_mod_cast h

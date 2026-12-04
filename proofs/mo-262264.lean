import OMAStatements.S_mo_262264

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  simpa only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_one] using
    norm_sum_le ((Finset.Icc 1 q).filter (fun x => Nat.Coprime x q))
      (fun x => Complex.exp ((φ x : ℂ) * Complex.I))

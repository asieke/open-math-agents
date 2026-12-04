import OMAStatements.S_mo_217402

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn hmul
  have hcoprime : IsCoprime (q * n) f := hq.mul_left hn
  have hdvd : f ∣ q * n := ⟨m, hmul.trans (mul_comm m f)⟩
  exact hcoprime.symm.isUnit_of_dvd hdvd

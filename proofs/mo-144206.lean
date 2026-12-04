import OMAStatements.S_mo_144206

open OMA.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have mul_fst (x : A) : (eps * x).fst = 0 := by
    simp [eps]
  have mul_snd (x : A) : (eps * x).snd = x.fst := by
    simp only [TrivSqZeroExt.snd_mul, eps, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, zero_smul, zero_add, op_smul_eq_mul, one_mul]
  have square : eps * eps = 0 := by
    simp [eps]
  refine ⟨?_, square, ?_, ?_⟩
  · intro h
    have hs : (1 : ℚ) = 0 := by
      simpa only [eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] using
        congrArg TrivSqZeroExt.snd h
    exact one_ne_zero hs
  · intro x
    constructor
    · intro h
      have hx : x.fst = 0 := by
        simpa only [mul_snd, TrivSqZeroExt.snd_zero] using congrArg TrivSqZeroExt.snd h
      refine ⟨TrivSqZeroExt.inl x.snd, TrivSqZeroExt.ext ?_ ?_⟩
      · exact (mul_fst _).trans hx.symm
      · rw [mul_snd, TrivSqZeroExt.fst_inl]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, square, zero_mul]
  · intro x hx h
    have hs : x.fst = 0 := by
      simpa only [mul_snd, TrivSqZeroExt.snd_zero] using congrArg TrivSqZeroExt.snd h
    exact one_ne_zero (hx.symm.trans hs)

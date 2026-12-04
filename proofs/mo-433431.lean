import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
  · intro x
    simpa only [Nat.cast_ofNat, dvd_def] using ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  · intro h
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have hne : (0 : ZMod 2) ≠ 1 := by decide +kernel
    apply hne
    apply h
    change (2 : ZMod 2) * 0 = 2 * 1
    simp only [htwo, zero_mul]

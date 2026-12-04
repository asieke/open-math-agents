import OMAStatements.S_mo_295630

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro hflat
    let v : ℤ × ZMod 2 := (0, 1)
    have hsmul : (2 : ℤ) • v = 0 := by
      rw [two_zsmul]
      apply Prod.ext
      · exact zero_add (0 : ℤ)
      · change (1 : ZMod 2) + 1 = 0
        decide +kernel
    have hv : v = 0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
    exact one_ne_zero (congrArg Prod.snd hv)
  · intro R _ x y hx hx_idem hy hy_idem
    have hneg : -x = x := neg_eq_iff_add_eq_zero.mpr (by simpa only [two_mul] using hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_add, hx, hy, add_zero]
    · rw [add_sq, hx, zero_mul, add_zero, hx_idem, hy_idem]
    · rw [hneg]
      exact ⟨hx, hx_idem⟩

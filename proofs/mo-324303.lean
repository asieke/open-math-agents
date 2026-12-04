import OMAStatements.S_mo_324303

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = (1 / 2 : ℝ) := by
    change ‖EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)‖ = 1 / 2
    rw [PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    calc
      ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le y w
      _ < 1 := by
        rw [hw]
        linarith
  · intro y
    exact (hasFDerivAt_id (𝕜 := ℝ) y).add_const w
  · rintro ⟨φ, hId, hTranslate⟩
    have hzero : ‖(0 : E)‖ < 1 / 4 := by norm_num
    have hw_zero : w = 0 := by
      simpa only [zero_add] using (hTranslate 0 hzero).symm.trans (hId 0 hzero)
    rw [hw_zero, norm_zero] at hw
    norm_num at hw

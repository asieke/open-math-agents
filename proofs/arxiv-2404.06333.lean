import OMAStatements.S_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ
  dsimp only [RingHom.comp_apply]
  let ι := HahnSeries.ofPowerSeries ℤ ℚ
  have hcancel : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    calc
      _ = Δ ^ ((1 : ℤ) + -16) * Δ ^ (15 : ℤ) := by
        rw [zpow_add₀ hΔ, zpow_one]
      _ = Δ ^ ((1 : ℤ) + -16 + 15) := (zpow_add₀ hΔ _ _).symm
      _ = 1 := by norm_num
  let f : PowerSeries ℚ :=
    PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) *
      (PowerSeries.C (1 / 12) + PowerSeries.X * a) * PowerSeries.C 8
  calc
    _ = (ι f * (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ))).coeff 0 := by
      dsimp only [ι, f]
      rw [map_mul, map_mul, map_mul]
      congr 1
      ac_rfl
    _ = PowerSeries.coeff 0 f := by
      rw [hcancel, mul_one]
      exact HahnSeries.ofPowerSeries_apply_coeff f 0
    _ = (k : ℚ) / 3 := by
      dsimp only [f]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, add_zero]
      ring

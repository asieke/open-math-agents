import OMAStatements.S_mo_194317

/-- For a natural number `k`, `((k+1)^2)^s = (k+1)^(2s)` as complex powers. -/
lemma OMA.mo194317_sq_cpow (k : ℕ) (s : ℂ) :
    ((((k : ℂ) + 1) ^ (2 : ℕ)) ^ s) = ((k : ℂ) + 1) ^ (2 * s) := by
  have h := Complex.natCast_cpow_natCast_mul (k + 1) 2 s
  push_cast at h
  exact h.symm

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    ?_, ?_, ?_, ?_⟩
  · -- the spectral Dirichlet series of the round circle
    intro s hs
    have hre : 1 < (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    show 2 * riemannZeta (2 * s) = ∑' n : ℕ, (2 : ℂ) / (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [OMA.mo194317_sq_cpow n s, mul_one_div]
  · intro s
    rfl
  · -- the completion agrees with gamma factor times the series
    intro s hs
    have hre : 0 < (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    have hne : (2 * s) ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
    have hG : (2 * s).Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
    show 2 * completedRiemannZeta (2 * s) = (2 * s).Gammaℝ * (2 * riemannZeta (2 * s))
    rw [riemannZeta_def_of_ne_zero hne]
    field_simp
  · -- the functional equation under `s ↦ 1/2 - s`
    intro s
    show 2 * completedRiemannZeta (2 * (1 / 2 - s)) = 2 * completedRiemannZeta (2 * s)
    have h : 2 * (1 / 2 - s) = 1 - 2 * s := by ring
    rw [h, completedRiemannZeta_one_sub]

import OMAStatements.S_arxiv_2403_03158

/-- With `h r = (1 - r ^ α) ^ 2`, the integrand is `h''' r * (2 - r) ^ 2 / 2`, whose antiderivative
is the Taylor expression `h'' r * (2 - r) ^ 2 / 2 + h' r * (2 - r) + h r`. -/
theorem OMA.taylorAntideriv (α r : ℝ) (hr0 : r ≠ 0) :
    HasDerivAt (fun r : ℝ =>
        (α ^ 2 * (r ^ (α - 1) * r ^ (α - 1)) - (1 - r ^ α) * (α * (α - 1) * r ^ (α - 2)))
          * ((2 - r) * (2 - r)) - 2 * (1 - r ^ α) * (α * r ^ (α - 1)) * (2 - r)
          + (1 - r ^ α) * (1 - r ^ α))
      ((3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r := by
  have ha : HasDerivAt (fun r : ℝ => r ^ α) (α * r ^ (α - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr0)
  have hb : HasDerivAt (fun r : ℝ => r ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
    have := Real.hasDerivAt_rpow_const (x := r) (p := α - 1) (Or.inl hr0)
    rwa [show α - 1 - 1 = α - 2 by ring] at this
  have hc : HasDerivAt (fun r : ℝ => r ^ (α - 2)) ((α - 2) * r ^ (α - 3)) r := by
    have := Real.hasDerivAt_rpow_const (x := r) (p := α - 2) (Or.inl hr0)
    rwa [show α - 2 - 1 = α - 3 by ring] at this
  have hid : HasDerivAt (fun r : ℝ => 2 - r) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 2
  have h1a : HasDerivAt (fun r : ℝ => 1 - r ^ α) (-(α * r ^ (α - 1))) r := ha.const_sub 1
  have hF := (((((hb.mul hb).const_mul (α ^ 2)).sub (h1a.mul (hc.const_mul (α * (α - 1))))).mul
    (hid.mul hid)).sub (((h1a.const_mul 2).mul (hb.const_mul α)).mul hid)).add (h1a.mul h1a)
  refine hF.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα0 hα2
  have key : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun r : ℝ =>
          (α ^ 2 * (r ^ (α - 1) * r ^ (α - 1)) - (1 - r ^ α) * (α * (α - 1) * r ^ (α - 2)))
            * ((2 - r) * (2 - r)) - 2 * (1 - r ^ α) * (α * r ^ (α - 1)) * (2 - r)
            + (1 - r ^ α) * (1 - r ^ α))
        ((3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
          (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    exact OMA.taylorAntideriv α r (by linarith [hr.1])
  have hcont : ContinuousOn (fun r : ℝ => (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
          (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2)
        (Set.uIcc (1 : ℝ) 2) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro r hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    apply ContinuousAt.continuousWithinAt
    have h0 := Real.continuousAt_rpow_const r α (Or.inl hr0)
    have h1 := Real.continuousAt_rpow_const r (α - 1) (Or.inl hr0)
    have h2 := Real.continuousAt_rpow_const r (α - 2) (Or.inl hr0)
    have h3 := Real.continuousAt_rpow_const r (α - 3) (Or.inl hr0)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key hcont.intervalIntegrable]
  have h2 : (1 : ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) hα0
  simp only [Real.one_rpow]
  have h3 : (0 : ℝ) < (2 ^ α - 1) ^ 2 := by
    have : (0 : ℝ) < 2 ^ α - 1 := by linarith
    positivity
  nlinarith [h3]

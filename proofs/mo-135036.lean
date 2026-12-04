import OMAStatements.S_mo_135036

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    have hfirst :
        deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) =
          fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
      funext y
      exact (((Real.hasDerivAt_arctan' y).const_mul (1 - t)).const_add 10).deriv
    have hden : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id' x).fun_pow 2).const_add 1
    have hden_ne : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hsecond : deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x =
        (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) :=
      ((hden.inv hden_ne).const_mul (1 - t)).deriv
    have htime : deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t =
        -Real.arctan x := by
      simpa only [neg_mul, one_mul] using
        ((((hasDerivAt_id' t).const_sub 1).mul_const (Real.arctan x)).const_add 10).deriv
    have hatan : |Real.arctan x| < 2 := by
      have hlower := Real.neg_pi_div_two_lt_arctan x
      have hupper := Real.arctan_lt_pi_div_two x
      have hpi := Real.pi_lt_four
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcoef : |1 - t| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hprod : |(1 - t) * Real.arctan x| < 4 := by
      rw [abs_mul]
      calc
        |1 - t| * |Real.arctan x| ≤ 2 * |Real.arctan x| :=
          mul_le_mul_of_nonneg_right hcoef.le (abs_nonneg _)
        _ < 4 := by linarith
    have hu : 0 < 10 + (1 - t) * Real.arctan x := by
      have hlower := (abs_lt.mp hprod).1
      linarith
    rw [hfirst, hsecond, htime, div_mul_cancel₀ _ hu.ne']
    ring
  · intro a b hab
    simpa only [sub_zero, one_mul] using add_le_add (le_refl (10 : ℝ)) (Real.arctan_mono hab)
  · intro t ht0 ht3 a b hab
    exact neg_le_neg (Real.arctan_mono hab)
  · intro hm
    have h := hm (show (0 : ℝ) ≤ 1 by norm_num)
    have hlt : Real.arctan (0 : ℝ) < Real.arctan 1 :=
      Real.arctan_strictMono (by norm_num)
    change 10 + (1 - 2) * Real.arctan (0 : ℝ) ≤ 10 + (1 - 2) * Real.arctan 1 at h
    linarith

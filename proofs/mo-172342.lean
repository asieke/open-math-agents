import OMAStatements.S_mo_172342

open Complex

lemma oma_f_contDiff : ContDiff ℂ ⊤ (fun z : ℂ => (Gamma z)⁻¹) :=
  differentiable_one_div_Gamma.contDiff

lemma oma_g_hasDeriv :
    HasDerivAt (fun z : ℂ => (Gamma (z + 1))⁻¹) (Real.eulerMascheroniConstant : ℂ) 0 := by
  have h1 : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    have := differentiableAt_Gamma_one.hasDerivAt
    have hd : deriv Gamma 1 = -(Real.eulerMascheroniConstant : ℂ) := by
      have := digamma_one
      rw [digamma_def, logDeriv_apply, Gamma_one, div_one] at this
      exact this
    rwa [hd] at this
  have h2 : HasDerivAt (fun z : ℂ => Gamma (z + 1)) (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h1' : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0:ℂ) + 1) := by
      simpa using h1
    exact (h1'.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).add_const 1)).congr_deriv (by ring)
  have h3 := h2.inv (by simp [Gamma_one])
  have e : -(-(Real.eulerMascheroniConstant : ℂ)) / Gamma (0 + 1) ^ 2
      = (Real.eulerMascheroniConstant : ℂ) := by simp [Gamma_one]
  rw [e] at h3
  exact h3

lemma oma_split (n : ℕ) :
    iteratedDeriv (n + 1) (fun z : ℂ => (Gamma z)⁻¹) 0
      = (n + 1 : ℂ) * iteratedDeriv n (fun z : ℂ => (Gamma (z + 1))⁻¹) 0 := by
  have hfun : (fun z : ℂ => (Gamma z)⁻¹) = (fun z : ℂ => z * (Gamma (z + 1))⁻¹) := by
    funext z
    simp [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]
  have hg : ContDiff ℂ ⊤ (fun z : ℂ => (Gamma (z + 1))⁻¹) :=
    oma_f_contDiff.comp (contDiff_id.add contDiff_const)
  rw [hfun, iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℂ _ (fun z : ℂ => z) 0) (hg.of_le le_top).contDiffAt]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [iteratedDeriv_fun_id_zero]

lemma oma_refl :
    (fun z : ℂ => (Gamma z)⁻¹ * (Gamma (-z))⁻¹)
      = (fun z : ℂ => z * (-Complex.sin (Real.pi * z) / Real.pi)) := by
  funext z
  have h1 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-z)
  have h2 := Gamma_mul_Gamma_one_sub z
  rw [show -z + 1 = 1 - z by ring] at h1
  rw [h1, show (Gamma z)⁻¹ * (-z * (Gamma (1 - z))⁻¹) = -z * (Gamma z * Gamma (1 - z))⁻¹ by
    rw [mul_inv]; ring, h2, inv_div]
  ring

lemma oma_sin3 :
    iteratedDeriv 3 (fun z : ℂ => -Complex.sin (Real.pi * z) / Real.pi) 0 = (Real.pi : ℂ) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have d1 : deriv (fun z : ℂ => -Complex.sin (Real.pi * z) / Real.pi)
      = fun z => -Complex.cos (Real.pi * z) := by
    funext z
    have := (((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin.neg).div_const (Real.pi : ℂ)
    refine this.deriv.trans ?_; simp; field_simp
  have d2 : deriv (fun z : ℂ => -Complex.cos (Real.pi * z))
      = fun z => Real.pi * Complex.sin (Real.pi * z) := by
    funext z
    have := (((hasDerivAt_id z).const_mul (Real.pi : ℂ)).ccos.neg)
    refine this.deriv.trans ?_; simp; ring
  have d3 : deriv (fun z : ℂ => Real.pi * Complex.sin (Real.pi * z))
      = fun z => Real.pi ^ 2 * Complex.cos (Real.pi * z) := by
    funext z
    have := (((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin.const_mul (Real.pi : ℂ))
    refine this.deriv.trans ?_; simp; ring
  rw [iteratedDeriv_succ', d1, iteratedDeriv_succ', d2, iteratedDeriv_succ', d3]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  set F := fun z : ℂ => (Gamma z)⁻¹ with hF
  have hFc : ContDiff ℂ ⊤ F := oma_f_contDiff
  have f0 : iteratedDeriv 0 F 0 = 0 := by simp [hF, Gamma_zero]
  have f1 : iteratedDeriv 1 F 0 = 1 := by
    rw [hF, oma_split 0]; simp [Gamma_one]
  have f2 : iteratedDeriv 2 F 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
    rw [hF, oma_split 1, iteratedDeriv_one, oma_g_hasDeriv.deriv]; norm_num
  have hL : iteratedDeriv 4 (fun z => F z * F (-z)) 0
      = 6 * iteratedDeriv 2 F 0 ^ 2 - 8 * iteratedDeriv 1 F 0 * iteratedDeriv 3 F 0 := by
    have hneg : ContDiff ℂ ⊤ (fun z => F (-z)) := hFc.comp contDiff_neg
    rw [iteratedDeriv_fun_mul (hFc.of_le le_top).contDiffAt (hneg.of_le le_top).contDiffAt]
    simp only [iteratedDeriv_comp_neg, neg_zero, Finset.sum_range_succ, Finset.sum_range_zero, f0]
    simp [Nat.choose]
    ring
  have hR : iteratedDeriv 4 (fun z => F z * F (-z)) 0 = 4 * (Real.pi : ℂ) ^ 2 := by
    rw [hF, oma_refl]
    rw [iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℂ _ (fun z : ℂ => z) 0) (by fun_prop)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_fun_id_zero]
    simpa using oma_sin3
  refine ⟨by simpa using f0, by simpa using f1, ?_, ?_⟩
  · rw [f2]; norm_num
  · have h3 : iteratedDeriv 3 F 0 = 3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 2 := by
      rw [hL, f1, f2] at hR
      linear_combination (-1/8 : ℂ) * hR
    rw [h3]; norm_num [Nat.factorial]; ring

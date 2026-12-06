import OMAStatements.S_mo_360529

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.Aux360529

lemma integrable_ind (a b : ℝ) (c : ℂ) :
    Integrable ((Ioc a b).indicator (fun _ : ℝ => c)) := by
  refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
  exact integrableOn_const (by simp)

lemma memLp_bound (p : ℝ) (hp : 1 < p) :
    MemLp (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-1 : ℝ)) (ENNReal.ofReal p) := by
  have hm : AEStronglyMeasurable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-1 : ℝ)) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  rw [← integrable_norm_rpow_iff hm (by simp; linarith) (by simp)]
  rw [ENNReal.toReal_ofReal (by linarith)]
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simpa using hp)
  refine h.congr (ae_of_all _ fun ξ => ?_)
  have h1 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
  show (1 + ‖ξ‖) ^ (-p) = ‖(1 + ‖ξ‖) ^ (-1 : ℝ)‖ ^ p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le]
  simp

lemma fourier_cont (a b : ℝ) (c : ℂ) :
    Continuous (𝓕 ((Ioc a b).indicator (fun _ : ℝ => c))) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) (integrable_ind a b c)

lemma fourier_bound1 (a b : ℝ) (c : ℂ) (ξ : ℝ) :
    ‖𝓕 ((Ioc a b).indicator (fun _ : ℝ => c)) ξ‖ ≤ ‖c‖ * |b - a| := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) _ ξ).trans ?_
  have : (fun v : ℝ => ‖(Ioc a b).indicator (fun _ : ℝ => c) v‖)
      = (Ioc a b).indicator (fun _ : ℝ => ‖c‖) := by
    ext v
    by_cases hv : v ∈ Ioc a b <;> simp [hv]
  rw [this, integral_indicator measurableSet_Ioc]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul]
  rw [mul_comm]
  gcongr
  simp only [measureReal_def, Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal']
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma fourier_bound2 (a b : ℝ) (c : ℂ) (ξ : ℝ) (hξ : ξ ≠ 0) :
    ‖𝓕 ((Ioc a b).indicator (fun _ : ℝ => c)) ξ‖ ≤ ‖c‖ / |ξ| := by
  rcases le_or_gt b a with hab | hab
  · rw [Ioc_eq_empty (not_lt.2 hab), indicator_empty, Real.fourier_real_eq]
    simp only [smul_zero, integral_zero, norm_zero]
    positivity
  · set k : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I with hk
    have hk0 : k ≠ 0 := by
      rw [hk]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
    have hnk : ‖k‖ = 2 * Real.pi * |ξ| := by
      rw [hk, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_mul]
      simp [abs_of_pos Real.pi_pos]
    have hexp : ∀ t : ℝ, ‖Complex.exp (k * t)‖ = 1 := by
      intro t
      rw [Complex.norm_exp]
      simp [hk]
    have key : 𝓕 ((Ioc a b).indicator (fun _ : ℝ => c)) ξ
        = (Complex.exp (k * b) - Complex.exp (k * a)) / k * c := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      have h1 : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
            (Ioc a b).indicator (fun _ : ℝ => c) v)
          = (Ioc a b).indicator (fun v : ℝ => Complex.exp (k * v) * c) := by
        ext v
        by_cases hv : v ∈ Ioc a b
        · simp only [indicator_of_mem hv, smul_eq_mul, hk]
          congr 2
          push_cast
          ring
        · simp [indicator_of_notMem hv]
      rw [h1, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_mul_const,
        integral_exp_mul_complex hk0]
    rw [key, norm_mul, norm_div, hnk]
    have h2 : ‖Complex.exp (k * b) - Complex.exp (k * a)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hexp, hexp]
      norm_num
    have hξ' : 0 < |ξ| := abs_pos.2 hξ
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [mul_comm, div_eq_mul_inv ‖c‖]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have : |ξ|⁻¹ * (2 * Real.pi * |ξ|) = 2 * Real.pi := by
      field_simp
    rw [this]
    linarith

lemma fourier_bound (a b : ℝ) (c : ℂ) (ξ : ℝ) :
    ‖𝓕 ((Ioc a b).indicator (fun _ : ℝ => c)) ξ‖
      ≤ (2 * ‖c‖ * (|b - a| + 1)) * ‖(1 + ‖ξ‖) ^ (-1 : ℝ)‖ := by
  have h1 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h1.le _), Real.rpow_neg_one, ← div_eq_mul_inv,
    le_div_iff₀ h1, Real.norm_eq_abs]
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hba : 0 ≤ |b - a| := abs_nonneg _
  have hF : 0 ≤ ‖𝓕 ((Ioc a b).indicator (fun _ : ℝ => c)) ξ‖ := norm_nonneg _
  rcases le_or_gt |ξ| 1 with h | h
  · have hb := fourier_bound1 a b c ξ
    nlinarith [mul_nonneg hc hba, abs_nonneg ξ]
  · have hξ : ξ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h
      linarith
    have hb := fourier_bound2 a b c ξ hξ
    have hξ' : 0 < |ξ| := by linarith
    rw [le_div_iff₀ hξ'] at hb
    nlinarith [mul_nonneg hc hba]

end OMA.Aux360529

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  have hfe : f = fun x => ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x := funext hf
  have hF : 𝓕 f = fun ξ => ∑ i ∈ s, 𝓕 ((Ioc (a i) (b i)).indicator (fun _ : ℝ => c i)) ξ := by
    ext ξ
    rw [hfe]
    simp only [Real.fourier_eq, Finset.smul_sum]
    rw [integral_finsetSum]
    intro i _
    exact (Real.fourierIntegral_convergent_iff ξ).2 (OMA.Aux360529.integrable_ind _ _ _)
  rw [hF]
  refine memLp_finsetSum s fun i _ => ?_
  exact MemLp.of_le_mul (OMA.Aux360529.memLp_bound p hp)
    (OMA.Aux360529.fourier_cont _ _ _).aestronglyMeasurable
    (ae_of_all _ (OMA.Aux360529.fourier_bound _ _ _))

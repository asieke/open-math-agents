import OMAStatements.S_mo_14658

open MeasureTheory ProbabilityTheory

namespace OMA

private lemma moments_eq_of_map_eq {μ ν : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (h : μ.map f = ν.map f) :
    (∫ p, f p ∂μ) = (∫ p, f p ∂ν) ∧ variance f μ = variance f ν := by
  have mean_map (ρ : Measure (ℝ × ℝ)) :
      (∫ x, x ∂(ρ.map f)) = ∫ p, f p ∂ρ :=
    integral_map (f := id) hf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
  constructor
  · rw [← mean_map μ, ← mean_map ν, h]
  · rw [← variance_id_map (μ := μ) hf.aemeasurable,
      ← variance_id_map (μ := ν) hf.aemeasurable, h]

private lemma mean_linear_combination (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (a b : ℝ) :
    (∫ p, a * p.1 + b * p.2 ∂ρ) =
      a * (∫ p : ℝ × ℝ, p.1 ∂ρ) + b * (∫ p : ℝ × ℝ, p.2 ∂ρ) := by
  have hx : Integrable (Prod.fst : ℝ × ℝ → ℝ) ρ :=
    IsGaussian.integrable_dual ρ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hy : Integrable (Prod.snd : ℝ × ℝ → ℝ) ρ :=
    IsGaussian.integrable_dual ρ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul, integral_const_mul]

private lemma variance_linear_combination (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (a b : ℝ) :
    variance (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ρ =
      a ^ 2 * variance Prod.fst ρ + b ^ 2 * variance Prod.snd ρ +
        (2 * a * b) * covariance Prod.fst Prod.snd ρ := by
  have hx : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  have hy : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  change variance (a • (Prod.fst : ℝ × ℝ → ℝ) + b • (Prod.snd : ℝ × ℝ → ℝ)) ρ = _
  rw [variance_add (hx.const_smul a) (hy.const_smul b), variance_smul, variance_smul,
    covariance_smul_left, covariance_smul_right]
  generalize variance Prod.fst ρ = vx, variance Prod.snd ρ = vy,
    covariance Prod.fst Prod.snd ρ = c
  ring

private lemma dual_eq_linear_combination (L : StrongDual ℝ (ℝ × ℝ)) :
    (L : ℝ × ℝ → ℝ) = fun p ↦ L (1, 0) * p.1 + L (0, 1) * p.2 := by
  funext p
  have hp : p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
    ext <;> simp [smul_eq_mul]
  calc
    L p = L (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg L hp.symm
    _ = _ := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [mul_comm p.1, mul_comm p.2]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb hx hy hspread
  obtain ⟨hmx, hvx⟩ := OMA.moments_eq_of_map_eq measurable_fst hx
  obtain ⟨hmy, hvy⟩ := OMA.moments_eq_of_map_eq measurable_snd hy
  have hvc := (OMA.moments_eq_of_map_eq (by fun_prop) hspread).2
  rw [OMA.variance_linear_combination, OMA.variance_linear_combination, hvx, hvy] at hvc
  have hcov : covariance Prod.fst Prod.snd μ = covariance Prod.fst Prod.snd ν :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha) hb)
      (add_left_cancel hvc)
  apply Measure.ext_of_charFunDual
  funext L
  have hmean : (∫ p, L p ∂μ) = (∫ p, L p ∂ν) := by
    change integral μ (L : ℝ × ℝ → ℝ) = integral ν (L : ℝ × ℝ → ℝ)
    rw [OMA.dual_eq_linear_combination L, OMA.mean_linear_combination,
      OMA.mean_linear_combination, hmx, hmy]
  have hvar : variance L μ = variance L ν := by
    rw [OMA.dual_eq_linear_combination L, OMA.variance_linear_combination,
      OMA.variance_linear_combination, hvx, hvy, hcov]
  have hmap : μ.map L = ν.map L := by
    rw [IsGaussian.map_eq_gaussianReal (μ := μ), IsGaussian.map_eq_gaussianReal (μ := ν),
      hmean, hvar]
  simp only [charFunDual_eq_charFun_map_one, hmap]

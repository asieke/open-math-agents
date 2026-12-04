import OMAStatements.S_mo_157133

open MeasureTheory Filter Topology NNReal

namespace OMA.S_mo_157133

private abbrev Path := Fin 1 → ℝ≥0

private noncomputable def point (n : ℕ) : Path := fun _ => (n + 1 : ℕ)

private noncomputable def weight (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 3)⁻¹

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

private noncomputable def sequence (n : ℕ) : ProbabilityMeasure Path :=
  ⟨ENNReal.ofReal (1 - weight n) • Measure.dirac 0 +
    ENNReal.ofReal (weight n) • Measure.dirac (point n), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (weight_le_one n)) (weight_nonneg n),
      sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma sequence_supported (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(sequence n : Measure Path), ∀ i, ω i ∈ gridU n := by
  have hzero : ∀ᵐ ω ∂(Measure.dirac (0 : Path)), ∀ i, ω i ∈ gridU n := by
    simp only [ae_dirac_eq, eventually_pure]
    intro i
    exact ⟨0, by simp⟩
  have hpoint : ∀ᵐ ω ∂(Measure.dirac (point n)), ∀ i, ω i ∈ gridU n := by
    simp only [ae_dirac_eq, eventually_pure]
    intro i
    refine ⟨(n + 1) * n, ?_⟩
    have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [point, Nat.cast_mul, hn']
  exact ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure hzero _, Measure.ae_smul_measure hpoint _⟩

private lemma integrable_weighted_dirac (f : Path → ℝ) (x : Path) (c : ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma sequence_integrable (n : ℕ) (f : Path → ℝ) :
    Integrable f (sequence n : Measure Path) :=
  (integrable_weighted_dirac f 0 (1 - weight n)).add_measure
    (integrable_weighted_dirac f (point n) (weight n))

private lemma sequence_integral (n : ℕ) (f : Path → ℝ) :
    ∫ ω, f ω ∂(sequence n : Measure Path) =
      (1 - weight n) * f 0 + weight n * f (point n) := by
  change (∫ ω, f ω ∂(ENNReal.ofReal (1 - weight n) • Measure.dirac 0 +
    ENNReal.ofReal (weight n) • Measure.dirac (point n))) = _
  rw [integral_add_measure (integrable_weighted_dirac f 0 (1 - weight n))
    (integrable_weighted_dirac f (point n) (weight n))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (weight_le_one n)),
    ENNReal.toReal_ofReal (weight_nonneg n)]

private lemma weight_tendsto_zero : Tendsto weight atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ (3 : ℕ))⁻¹) atTop (𝓝 0)
  simpa only [inv_pow, zero_pow (by decide : (3 : ℕ) ≠ 0)] using h.pow 3

private lemma sequence_tendsto : Tendsto sequence atTop (𝓝 (diracProba (0 : Path))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [sequence_integral, diracProba, ProbabilityMeasure.coe_mk, integral_dirac]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => weight n * (2 * ‖f‖)) ?_ ?_
  · intro n
    calc
      dist ((1 - weight n) * f 0 + weight n * f (point n)) (f 0) =
          weight n * dist (f (point n)) (f 0) := by
        have h : (1 - weight n) * f 0 + weight n * f (point n) - f 0 =
            weight n * (f (point n) - f 0) := by ring
        rw [Real.dist_eq, Real.dist_eq, h, abs_mul, abs_of_nonneg (weight_nonneg n)]
      _ ≤ weight n * (2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left (f.dist_le_two_norm (point n) 0) (weight_nonneg n)
  · simpa only [zero_mul] using weight_tendsto_zero.mul_const (2 * ‖f‖)

private lemma sequence_third_moment (n : ℕ) (i : Fin 1) :
    ∫ ω, ((ω i : ℝ≥0) : ℝ) ^ (3 : ℕ) ∂(sequence n : Measure Path) = 1 := by
  rw [sequence_integral]
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
    mul_zero, zero_add, point, Nat.cast_add, Nat.cast_one, weight]
  exact inv_mul_cancel₀ (by positivity)

end OMA.S_mo_157133

open OMA.S_mo_157133

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  have hgrid : ∀ n, 1 ≤ n →
      (∀ᵐ ω ∂(sequence n : Measure Path), ∀ i, ω i ∈ gridU n) ∧
        Integrable (fun ω : Path => ((Finset.univ.sup ω : ℝ≥0) : ℝ) ^ (3 : ℝ))
          (sequence n : Measure Path) :=
    fun n hn => ⟨sequence_supported n hn, sequence_integrable n _⟩
  have hlimit := h 1 (by omega) 3 (by norm_num) sequence (diracProba (0 : Path))
    hgrid sequence_tendsto (fun k hk => False.elim (by omega))
    ⟨1, fun n _ => by simp only [Real.rpow_ofNat, sequence_third_moment, le_refl]⟩
    (fun x => (x : ℝ) ^ (3 : ℕ)) (continuous_subtype_val.pow 3)
    ⟨1, fun x => by
      rw [Real.rpow_ofNat, abs_of_nonneg (by positivity), one_mul]
      linarith⟩
  have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [sequence_third_moment, diracProba, ProbabilityMeasure.coe_mk, integral_dirac,
      Pi.zero_apply, NNReal.coe_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using hlimit
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

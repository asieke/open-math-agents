import OMAStatements.S_mo_363511

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace OMA.P363511

lemma kt_tendsto (s : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t * s)) / t) (𝓝[>] 0) (𝓝 s) := by
  have h : HasDerivAt (fun t : ℝ => -Real.exp (-t * s)) s 0 := by
    have := (((hasDerivAt_id (0:ℝ)).neg).mul_const s).exp.neg
    exact this.congr_deriv (by simp)
  rw [hasDerivAt_iff_tendsto_slope] at h
  have h2 := h.mono_left (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx))
  refine h2.congr' ?_
  filter_upwards with t
  simp [slope_def_field]
  ring

lemma kt_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : 0 ≤ OMA.S_mo_363511.differenceKernel t s := by
  unfold OMA.S_mo_363511.differenceKernel
  apply div_nonneg _ ht.le
  have : Real.exp (-t * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := s.2; nlinarith
  linarith

lemma kt_le {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : OMA.S_mo_363511.differenceKernel t s ≤ s := by
  unfold OMA.S_mo_363511.differenceKernel
  rw [div_le_iff₀ ht]
  have := Real.add_one_le_exp (-t * s)
  nlinarith

lemma kt_le' {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : OMA.S_mo_363511.differenceKernel t s ≤ 1 / t := by
  unfold OMA.S_mo_363511.differenceKernel
  apply div_le_div_of_nonneg_right _ ht.le
  have := Real.exp_pos (-t * s)
  linarith

lemma kt_meas (t : ℝ) : Measurable (fun s : ℝ≥0 => OMA.S_mo_363511.differenceKernel t s) := by
  unfold OMA.S_mo_363511.differenceKernel
  fun_prop

lemma kt_int {t : ℝ} (ht : 0 < t) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun s : ℝ≥0 => OMA.S_mo_363511.differenceKernel t s) μ := by
  refine Integrable.of_bound (kt_meas t).aestronglyMeasurable (1 / t) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (kt_nonneg ht s)]
  exact kt_le' ht s

end OMA.P363511

open OMA.P363511

theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ h2 hK
  have hB : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine (h2.add (integrable_const (1:ℝ))).mono' (by fun_prop) ?_
    filter_upwards with s
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (NNReal.coe_nonneg s)]
    nlinarith [sq_nonneg ((s:ℝ) - 1)]
  have hconv : ∀ s : ℝ≥0, Tendsto (fun t => OMA.S_mo_363511.differenceKernel t s) (𝓝[>] 0)
      (𝓝 (s : ℝ)) := fun s => kt_tendsto s
  have hseq : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with n
    exact mem_Ioi.mpr Nat.one_div_pos_of_nat
  have hpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hlin : ∫⁻ s, ENNReal.ofReal (s : ℝ) ∂μA ≠ ⊤ := by
    have hF := lintegral_liminf_le (μ := μA) (u := atTop)
      (f := fun (n : ℕ) (s : ℝ≥0) => ENNReal.ofReal (OMA.S_mo_363511.differenceKernel (1 / ((n:ℝ) + 1)) s))
      (fun n => (kt_meas _).ennreal_ofReal)
    have heq : ∀ s : ℝ≥0, liminf (fun n : ℕ =>
        ENNReal.ofReal (OMA.S_mo_363511.differenceKernel (1 / ((n:ℝ) + 1)) s)) atTop
        = ENNReal.ofReal (s : ℝ) := by
      intro s
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hconv s).comp hseq)).liminf_eq
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ s, (s : ℝ) ∂μB)) ENNReal.ofReal_ne_top
      ((le_of_eq (lintegral_congr fun s => (heq s).symm)).trans (hF.trans ?_))
    refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (kt_int (hpos n) μA)
      (Eventually.of_forall (kt_nonneg (hpos n)))]
    apply ENNReal.ofReal_le_ofReal
    refine (hK _ (hpos n)).trans ?_
    exact integral_mono (kt_int (hpos n) μB) hB (kt_le (hpos n))
  have hA : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    have := integrable_toReal_of_lintegral_ne_top (by fun_prop) hlin
    refine this.congr ?_
    filter_upwards with s
    exact ENNReal.toReal_ofReal s.2
  have hDC : ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ], Integrable (fun s : ℝ≥0 => (s : ℝ)) μ →
      Tendsto (fun t => ∫ s, OMA.S_mo_363511.differenceKernel t s ∂μ) (𝓝[>] 0)
        (𝓝 (∫ s, (s : ℝ) ∂μ)) := by
    intro μ _ hμ
    refine tendsto_integral_filter_of_dominated_convergence (fun s => (s : ℝ)) ?_ ?_ hμ ?_
    · exact Eventually.of_forall fun t => (kt_meas t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (kt_nonneg ht s)]
      exact kt_le ht s
    · exact Eventually.of_forall hconv
  refine ⟨hA, hDC μA hA, ?_⟩
  refine le_of_tendsto_of_tendsto (hDC μA hA) (hDC μB hB) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact hK t ht

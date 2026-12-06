import OMAStatements.S_mo_212581

open MeasureTheory Set

namespace OMA.S_mo_212581

lemma lemB (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Icc (-1) 1))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (-1) 1 →
      ∫ x in (-1:ℝ)..1, v x * (φ x + x * deriv φ x) = 0) :
    ∀ x ∈ Ioo (-1:ℝ) 1, v x = v 0 := by
  set d := derivWithin v (Icc (-1:ℝ) 1) with hd
  have hdc : ContinuousOn d (Icc (-1) 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hvc : ContinuousOn v (Icc (-1) 1) := hv.continuousOn
  have hvd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivWithinAt v (d x) (Icc (-1) 1) x := fun x hx =>
    ((hv.differentiableOn (by simp)) x hx).hasDerivWithinAt
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (-1) 1 →
      ∫ x, φ x • (x * d x) = 0 := by
    intro φ hφ hc hs
    have h1 := h φ hφ hc hs
    have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by have := hs hm; simp at this)
    have hφ2 : φ (-1) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by have := hs hm; simp at this)
    have hder : ∀ x, HasDerivAt (fun t => t * φ t) (φ x + x * deriv φ x) x := by
      intro x
      have := ((hasDerivAt_id' x).fun_mul ((hφ.differentiable (by simp)) x).hasDerivAt)
      simpa using this
    have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := (-1:ℝ)) (b := 1) (u := v) (u' := d) (v := fun t => t * φ t)
      (v' := fun x => φ x + x * deriv φ x)
      (by simpa [uIcc_of_le (show (-1:ℝ) ≤ 1 by norm_num)] using hvd)
      (fun x _ => (hder x).hasDerivWithinAt)
      ((hdc.mono (by simp [uIcc_of_le (show (-1:ℝ) ≤ 1 by norm_num)])).intervalIntegrable)
      ((by fun_prop : Continuous fun x => φ x + x * deriv φ x).intervalIntegrable _ _)
    rw [h1] at ibp
    simp only [hφ1, hφ2, mul_zero, sub_zero, zero_sub, neg_eq_zero] at ibp
    have h2 : ∫ x in (-1:ℝ)..1, φ x • (x * d x) = 0 := by
      have : ∫ x in (-1:ℝ)..1, d x * (x * φ x) = 0 := by
        have := ibp.symm
        simpa using this
      rw [← this]
      congr 1; ext x; simp; ring
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h2
    rw [← h2]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm))
    simp [this]
  have hU : IsOpen (Ioo (-1:ℝ) 1) := isOpen_Ioo
  have hf : ContinuousOn (fun x => x * d x) (Ioo (-1) 1) :=
    (continuousOn_id.mul (hdc.mono Ioo_subset_Icc_self))
  have ae1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrableOn measurableSet_Ioo) key
  have ae2 : ∀ᵐ x : ℝ, x ∈ Ioo (-1:ℝ) 1 → d x = 0 := by
    filter_upwards [ae1, ((Set.countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ))] with x hx hx0
    intro hxm
    have := hx hxm
    simp at hx0
    simpa [hx0] using this
  have ae3 : d =ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] (fun _ => 0) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact ae2
  have heq := Measure.eqOn_open_of_ae_eq ae3 hU (hdc.mono Ioo_subset_Icc_self) continuousOn_const
  have hder : ∀ x ∈ Ioo (-1:ℝ) 1, deriv v x = 0 := by
    intro x hx
    have : d x = deriv v x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    rw [← this]; exact heq hx
  intro x hx
  exact hU.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun y hy => (hv.differentiableOn (by simp) y (Ioo_subset_Icc_self hy)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2) |>.differentiableWithinAt) hder hx (by norm_num : (0:ℝ) ∈ Ioo (-1) 1)


lemma sumeq (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    ∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv k (fun t => (![fun _ => (0:ℝ), fun t => t] : Fin (1+1) → ℝ → ℝ) k t * φ t) x
      = -(φ x + x * deriv φ x) := by
  have hder : HasDerivAt (fun t => t * φ t) (φ x + x * deriv φ x) x := by
    have := ((hasDerivAt_id' x).fun_mul ((hφ.differentiable (by simp)) x).hasDerivAt)
    simpa using this
  rw [Fin.sum_univ_two]
  simp [iteratedDeriv_one, hder.deriv]

lemma ker_u (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ Ioo (-1) 1) :
    ∫ x in (-1:ℝ)..1, (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) x) * -(φ x + x * deriv φ x) = 0 := by
  have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by have := hs hm; simp at this)
  have hder : ∀ x, HasDerivAt (fun t => t * φ t) (φ x + x * deriv φ x) x := by
    intro x
    have := ((hasDerivAt_id' x).fun_mul ((hφ.differentiable (by simp)) x).hasDerivAt)
    simpa using this
  have hc : Continuous fun x => φ x + x * deriv φ x := by
    have : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have := hφ.continuous
    fun_prop
  have hI : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun x => (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) x) * -(φ x + x * deriv φ x)) volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h1 : IntegrableOn (fun x => -(φ x + x * deriv φ x)) (Ioc a b) volume :=
      (hc.neg.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact Integrable.bdd_mul (c := 1) h1
      ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => by
        by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hI _ _ (by norm_num)) (hI _ _ (by norm_num))]
  have e1 : ∫ x in (-1:ℝ)..0, (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) x) * -(φ x + x * deriv φ x) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      have : x ∉ Ioi (0:ℝ) := by simpa using hx.2
      simp [Set.indicator_of_notMem this]
  have e2 : ∫ x in (0:ℝ)..1, (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) x) * -(φ x + x * deriv φ x) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x => -(φ x + x * deriv φ x))]
    · rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * φ t) (fun x _ => hder x)
          (hc.intervalIntegrable _ _)]
      simp [hφ1]
    · intro x hx
      have : x ∈ Ioi (0:ℝ) := hx.1
      simp [Set.indicator_of_mem this]
  rw [e1, e2]; simp


lemma lower (c : ℝ) (v : ℝ → ℝ) (hv : ∀ x ∈ Ioo (-1:ℝ) 1, v x = c) :
    1/2 ≤ ∫ x in (-1:ℝ)..1, ((Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) x) - v x) ^ 2 := by
  set u : ℝ → ℝ := Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ)) with hu
  have hae : ∫ x in (-1:ℝ)..1, (u x - v x) ^ 2 = ∫ x in (-1:ℝ)..1, (u x - c) ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1:ℝ)).ae_notMem (volume : Measure ℝ)] with x hx1 hx
    have hx' : x ∈ Ioo (-1:ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)] at hx
      exact ⟨hx.1, lt_of_le_of_ne hx.2 (by simpa using hx1)⟩
    rw [hv x hx']
  rw [hae]
  have hI : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun x => (u x - c) ^ 2) volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hm : Measurable fun x => (u x - c) ^ 2 := by
      have : Measurable u := measurable_const.indicator measurableSet_Ioi
      fun_prop
    refine Measure.integrableOn_of_bounded (M := (1 + |c|) ^ 2) (by simp) hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have : |u x - c| ≤ 1 + |c| := by
      by_cases hx : x ∈ Ioi (0:ℝ)
      · simp only [hu, Set.indicator_of_mem hx]
        calc |1 - c| ≤ |(1:ℝ)| + |c| := abs_sub _ _
          _ = 1 + |c| := by simp
      · simp only [hu, Set.indicator_of_notMem hx]; simp
    rw [Real.norm_eq_abs, ← sq_abs]
    simp only [abs_pow, abs_abs]
    have h0 : 0 ≤ |u x - c| := abs_nonneg _
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hI _ _ (by norm_num)) (hI _ _ (by norm_num))]
  have e1 : ∫ x in (-1:ℝ)..0, (u x - c) ^ 2 = c ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => c ^ 2)]
    · simp
    · intro x hx
      have : x ∉ Ioi (0:ℝ) := by simpa using hx.2
      simp [hu, Set.indicator_of_notMem this]
  have e2 : ∫ x in (0:ℝ)..1, (u x - c) ^ 2 = (1 - c) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 - c) ^ 2)]
    · simp
    · intro x hx
      have : x ∈ Ioi (0:ℝ) := hx.1
      simp [hu, Set.indicator_of_mem this]
  rw [e1, e2]
  nlinarith [sq_nonneg (c - 1/2)]

end OMA.S_mo_212581

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro H
  have hcs : ∀ k : Fin (1 + 1), ContDiff ℝ (⊤ : ℕ∞) (![fun _ => (0:ℝ), fun t => t] k) := by
    intro k
    fin_cases k
    · simpa using contDiff_const
    · exact contDiff_id
  have hm : Measurable (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ))) :=
    measurable_const.indicator measurableSet_Ioi
  have hu : OMA.S_mo_212581.InDistKer (-1) 1 ![fun _ => (0:ℝ), fun t => t]
      (Set.indicator (Ioi (0:ℝ)) (fun _ => (1:ℝ))) := by
    refine ⟨?_, ?_⟩
    · refine MemLp.of_bound (C := 1) hm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    · intro φ hφ hc hs
      simp only [OMA.S_mo_212581.sumeq φ hφ]
      exact OMA.S_mo_212581.ker_u φ hφ hs
  obtain ⟨v, hv, ⟨_, hvk⟩, hlt⟩ := H (-1) 1 (by norm_num) 1 ![fun _ => (0:ℝ), fun t => t] hcs
    _ hu (1/4) (by norm_num)
  have hconst := OMA.S_mo_212581.lemB v hv (by
    intro φ hφ hc hs
    have := hvk φ hφ hc hs
    simp only [OMA.S_mo_212581.sumeq φ hφ] at this
    have h2 : ∫ x in (-1:ℝ)..1, v x * (φ x + x * deriv φ x)
        = -∫ x in (-1:ℝ)..1, v x * -(φ x + x * deriv φ x) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x; ring
    rw [h2, this]; simp)
  have := OMA.S_mo_212581.lower (v 0) v hconst
  linarith

import OMAStatements.S_arxiv_1812_05715

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.S_arxiv_1812_05715

private noncomputable def circleCenter : ℂ := 2 * Complex.I

private noncomputable def unitCircleCurve (t : ℝ) : ℂ :=
  circleMap circleCenter 1 (2 * Real.pi * t)

private lemma closedBall_subset_upperHalfPlane :
    closedBall circleCenter 1 ⊆ upperHalfPlane := by
  intro w hw
  have hd : ‖w - circleCenter‖ ≤ 1 := by
    simpa only [mem_closedBall, Complex.dist_eq] using hw
  have him := (neg_le_abs (w - circleCenter).im).trans
    (Complex.abs_im_le_norm (w - circleCenter))
  have hc : circleCenter.im = 2 := by
    norm_num [circleCenter, Complex.mul_im]
  rw [Complex.sub_im, hc] at him
  change 0 < w.im
  linarith

private lemma unitCircleCurve_mem_upperHalfPlane (t : ℝ) :
    unitCircleCurve t ∈ upperHalfPlane :=
  closedBall_subset_upperHalfPlane (circleMap_mem_closedBall _ zero_le_one _)

private lemma unitCircleCurve_contDiff : ContDiff ℝ 1 unitCircleCurve :=
  (contDiff_circleMap _ _).comp (contDiff_const.mul contDiff_id)

private lemma unitCircleCurve_speed (t : ℝ) :
    ‖deriv unitCircleCurve t‖ = 2 * Real.pi := by
  have hlinear : HasDerivAt (fun s : ℝ => (2 * Real.pi) * s) (2 * Real.pi) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  rw [show deriv unitCircleCurve t = (2 * Real.pi) •
      (circleMap 0 1 (2 * Real.pi * t) * Complex.I) from
    ((hasDerivAt_circleMap circleCenter 1 (2 * Real.pi * t)).scomp t hlinear).deriv]
  rw [norm_smul_of_nonneg Real.two_pi_pos.le, norm_mul]
  simp

private lemma unitCircleCurve_isInterior : IsInteriorCurve unitCircleCurve := by
  refine ⟨unitCircleCurve_contDiff.contDiffOn, Or.inr ⟨?_, ?_⟩,
    fun t _ => unitCircleCurve_mem_upperHalfPlane t, ?_⟩
  · simpa only [unitCircleCurve, mul_zero, mul_one, zero_add] using
      (periodic_circleMap circleCenter 1 0).symm
  · intro s hs t ht heq
    have hinj : InjOn (circleMap circleCenter 1) (Ico 0 (2 * Real.pi)) :=
      injOn_circleMap_of_abs_sub_le' one_ne_zero (by rw [sub_zero])
    have hmap : MapsTo (fun x : ℝ => 2 * Real.pi * x) (Ico 0 1) (Ico 0 (2 * Real.pi)) := by
      intro x hx
      refine ⟨mul_nonneg Real.two_pi_pos.le hx.1, ?_⟩
      simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.two_pi_pos
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (hinj (hmap hs) (hmap ht) heq)
  · intro t _
    exact norm_pos_iff.mp (by rw [unitCircleCurve_speed]; exact Real.two_pi_pos)

private lemma circleCenter_notMem_image :
    circleCenter ∉ unitCircleCurve '' Icc 0 1 := by
  rintro ⟨t, _, ht⟩
  exact circleMap_ne_center one_ne_zero ht

private lemma norm_sq_le_circle_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlane) :
    ‖f circleCenter‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, ‖f (unitCircleCurve t)‖ ^ 2 := by
  have hclosure : closure (ball circleCenter |(1 : ℝ)|) ⊆ upperHalfPlane := by
    rw [abs_one]
    exact closure_ball_subset_closedBall.trans closedBall_subset_upperHalfPlane
  have hdiff : DiffContOnCl ℂ (fun w => f w ^ 2) (ball circleCenter |(1 : ℝ)|) :=
    ((hf.pow 2).mono hclosure).diffContOnCl
  have hmean : (∫ t in Icc (0 : ℝ) 1, f (unitCircleCurve t) ^ 2) =
      f circleCenter ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    calc
      (∫ t in (0 : ℝ)..1, f (unitCircleCurve t) ^ 2) =
          Real.circleAverage (fun w => f w ^ 2) circleCenter 1 := by
        unfold unitCircleCurve
        rw [intervalIntegral.integral_comp_mul_left
          (fun θ => f (circleMap circleCenter 1 θ) ^ 2) Real.two_pi_pos.ne']
        simp only [mul_zero, mul_one, Real.circleAverage_def]
      _ = f circleCenter ^ 2 := hdiff.circleAverage
  calc
    ‖f circleCenter‖ ^ 2 = ‖f circleCenter ^ 2‖ := (Complex.norm_pow _ _).symm
    _ = ‖∫ t in Icc (0 : ℝ) 1, f (unitCircleCurve t) ^ 2‖ := congrArg norm hmean.symm
    _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖f (unitCircleCurve t) ^ 2‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ t in Icc (0 : ℝ) 1, ‖f (unitCircleCurve t)‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun t => Complex.norm_pow (f (unitCircleCurve t)) 2)

private lemma center_value_le {f : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : InHardyUnitBall f)
    (hcurve : curveNormSq unitCircleCurve f ≤ ENNReal.ofReal (ε ^ 2)) :
    ‖f circleCenter‖ ≤ ε := by
  have hcont : ContinuousOn (fun t => f (unitCircleCurve t)) (Icc (0 : ℝ) 1) :=
    hf.1.continuousOn.comp unitCircleCurve_contDiff.continuous.continuousOn
      (fun t _ => unitCircleCurve_mem_upperHalfPlane t)
  have hint : IntegrableOn (fun t => ‖f (unitCircleCurve t)‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hcont.norm.pow 2).integrableOn_Icc
  have hspeed : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbound : ENNReal.ofReal (‖f circleCenter‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := calc
    _ ≤ ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, ‖f (unitCircleCurve t)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (norm_sq_le_circle_integral hf.1)
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖f (unitCircleCurve t)‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ curveNormSq unitCircleCurve f := by
      apply lintegral_mono
      intro t
      simp only [unitCircleCurve_speed]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg _) hspeed)
    _ ≤ _ := hcurve
  have hsquared := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hbound
  exact (sq_le_sq₀ (norm_nonneg _) hε).mp hsquared

private lemma optimalValue_circle_bounds {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ optimalValue unitCircleCurve circleCenter ε ∧
      optimalValue unitCircleCurve circleCenter ε ≤ ε := by
  let values : Set ℝ := {r | ∃ f : ℂ → ℂ, InHardyUnitBall f ∧
    curveNormSq unitCircleCurve f ≤ ENNReal.ofReal (ε ^ 2) ∧ r = ‖f circleCenter‖}
  change 0 ≤ sSup values ∧ sSup values ≤ ε
  have hzero : 0 ∈ values := by
    refine ⟨fun _ => 0, ⟨differentiableOn_const 0, ?_⟩, ?_, by simp⟩
    · intro y hy
      simp
    · simp [curveNormSq]
  have hupper : ∀ r ∈ values, r ≤ ε := by
    rintro r ⟨f, hf, hcurve, rfl⟩
    exact center_value_le hε hf hcurve
  exact ⟨le_csSup ⟨ε, hupper⟩ hzero, csSup_le ⟨0, hzero⟩ hupper⟩

end OMA.S_arxiv_1812_05715

open OMA.S_arxiv_1812_05715

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05715.main) := by
  intro h
  have hc : circleCenter ∈ upperHalfPlane :=
    closedBall_subset_upperHalfPlane (mem_closedBall_self zero_le_one)
  obtain ⟨a, ha, hlim⟩ :=
    h unitCircleCurve unitCircleCurve_isInterior circleCenter hc circleCenter_notMem_image
  have hsmall : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hone : 1 ≤ a := by
    apply ge_of_tendsto hlim
    filter_upwards [hsmall, hlim.eventually_const_lt ha.1] with ε hε hquot
    have ⟨hnonneg, hle⟩ := optimalValue_circle_bounds hε.1.le
    have hpos : 0 < optimalValue unitCircleCurve circleCenter ε := by
      refine lt_of_le_of_ne hnonneg ?_
      intro heq
      rw [← heq, Real.log_zero, zero_div] at hquot
      exact (lt_irrefl 0) hquot
    exact (le_div_iff_of_neg (Real.log_neg hε.1 hε.2)).2
      (by simpa only [one_mul] using Real.log_le_log hpos hle)
  exact (not_lt_of_ge hone) ha.2

import OMAStatements.S_mo_151087
open MeasureTheory Real Set
open scoped ENNReal

namespace OMA151087Aux

lemma radial (r k : ℝ) (hr : 0 < r) (hk : |k| ≤ 1) :
    (max r (3/5))^3 - max r (3/5) - (1/2) * (r * k) ≤ 0 ↔ r^2 ≤ 1 + k/2 := by
  have hk1 := (abs_le.mp hk).1
  have hk2 := (abs_le.mp hk).2
  rcases le_total r (3/5) with h | h
  · rw [max_eq_right h]
    constructor
    · intro _; nlinarith
    · intro _; nlinarith
  · rw [max_eq_left h]
    constructor
    · intro H
      have : r * (r^2 - 1 - k/2) ≤ 0 := by nlinarith
      have := nonpos_of_mul_nonpos_right this hr
      nlinarith
    · intro H
      have : r * (r^2 - 1 - k/2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
      nlinarith

lemma inner_int (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (Iic R).indicator 1 r = ENNReal.ofReal (R^2/2) := by
  have : (fun r => ENNReal.ofReal r * (Iic R).indicator 1 r) = (Iic R).indicator (fun r => ENNReal.ofReal r) := by
    ext r; by_cases h : r ∈ Iic R <;> simp [h]
  rw [this, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have e : Iic R ∩ Ioi 0 = Ioc 0 R := by ext; simp [and_comm]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hR, integral_id]; congr 1; ring
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hx.1.le)

lemma outer_int (α β : ℝ) (h : ∀ θ : ℝ, 0 ≤ 1 + (α * cos θ + β * sin θ) / 2) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ((1 + (α * cos θ + β * sin θ) / 2) / 2) = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have h1 : ∀ θ : ℝ, (1 + (α * cos θ + β * sin θ) / 2) / 2 = 1/2 + (α/4) * cos θ + (β/4) * sin θ := by
      intro θ; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    · simp; ring
    all_goals first
      | exact (continuous_const.intervalIntegrable _ _)
      | exact ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
      | exact ((continuous_const.mul continuous_sin).intervalIntegrable _ _)
      | exact ((continuous_const.add (continuous_const.mul continuous_cos)).intervalIntegrable _ _)
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact ae_of_all _ (fun θ => by have := h θ; positivity)

def A2 (α β : ℝ) : Set (ℝ × ℝ) := {q | (max √(q.1^2+q.2^2) (3/5))^3 - max √(q.1^2+q.2^2) (3/5)
    - (1/2) * (q.1 * α + q.2 * β) ≤ 0}

lemma A2_meas (α β : ℝ) : MeasurableSet (A2 α β) := by
  unfold A2
  exact measurableSet_le (by fun_prop) measurable_const

lemma vol2 (α β : ℝ) (hk : ∀ θ, |α * cos θ + β * sin θ| ≤ 1) :
    volume (A2 α β) = ENNReal.ofReal π := by
  rw [← lintegral_indicator_one (A2_meas α β), ← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
  · rw [← outer_int α β (fun θ => by have := (abs_le.mp (hk θ)).1; linarith)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hk1 := (abs_le.mp (hk θ)).1
    have hI := inner_int (√(1 + (α * cos θ + β * sin θ) / 2)) (sqrt_nonneg _)
    rw [sq_sqrt (by linarith)] at hI
    rw [← hI]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr : 0 < r := hr
    have key : polarCoord.symm (r, θ) ∈ A2 α β ↔ r ∈ Iic (√(1 + (α * cos θ + β * sin θ) / 2)) := by
      simp only [polarCoord_symm_apply, A2, mem_ofPred_eq, mem_Iic]
      have e1 : √((r * cos θ)^2 + (r * sin θ)^2) = r := by
        rw [show (r * cos θ)^2 + (r * sin θ)^2 = r^2 by nlinarith [sin_sq_add_cos_sq θ]]
        exact sqrt_sq hr.le
      rw [e1, show r * cos θ * α + r * sin θ * β = r * (α * cos θ + β * sin θ) by ring,
        radial r _ hr (hk θ), Real.le_sqrt hr.le (by linarith)]
    by_cases h : polarCoord.symm (r, θ) ∈ A2 α β
    · rw [indicator_of_mem h, indicator_of_mem (key.mp h)]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (key.mpr h'))]; simp
  · apply Measurable.aemeasurable
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    exact (measurable_one.indicator (A2_meas α β)).comp (by unfold polarCoord; fun_prop)


abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def S : Set E3 := {x | (max ‖x‖ (3/5))^3 - max ‖x‖ (3/5) - (1/2) * x 0 ≤ 0}

lemma S_closed : IsClosed S := isClosed_le (by fun_prop) continuous_const

lemma coord_le (x : E3) : |x 0| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x 0

lemma F_convex : ConvexOn ℝ univ (fun x : E3 => (max ‖x‖ (3/5))^3 - max ‖x‖ (3/5) - (1/2) * x 0) := by
  have hg : ConvexOn ℝ univ (fun x : E3 => max ‖x‖ (3/5)) :=
    (convexOn_norm convex_univ).sup (convexOn_const _ convex_univ)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1
  set gx := max ‖x‖ (3/5) with hgx
  set gy := max ‖y‖ (3/5) with hgy
  set gz := max ‖a • x + b • y‖ (3/5) with hgz
  have hx : 3/5 ≤ gx := le_max_right _ _
  have hy : 3/5 ≤ gy := le_max_right _ _
  have hz : 3/5 ≤ gz := le_max_right _ _
  set m := a * gx + b * gy with hm
  have hmz : gz ≤ m := h1
  have h2 : gz^3 - gz ≤ m^3 - m := by
    have : 0 ≤ (m - gz) * (m^2 + m * gz + gz^2 - 1) := by
      apply mul_nonneg <;> nlinarith
    nlinarith
  have h3 : m^3 ≤ a * gx^3 + b * gy^3 := by
    have := (convexOn_pow 3).2 (show gx ∈ Ici (0:ℝ) by simp; linarith)
      (show gy ∈ Ici (0:ℝ) by simp; linarith) ha hb hab
    simpa [smul_eq_mul] using this
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [← hgx, ← hgy, ← hgz]
  have hab' : b = 1 - a := by linarith
  subst hab'
  nlinarith

lemma S_convex : Convex ℝ S := by
  have := F_convex.convex_le 0
  simpa [S] using this

lemma S_bdd : S ⊆ Metric.closedBall 0 2 := by
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have h0 := coord_le x
  have hm : max ‖x‖ (3/5) = ‖x‖ := max_eq_left (by linarith)
  have : (max ‖x‖ (3/5))^3 - max ‖x‖ (3/5) - (1/2) * x 0 ≤ 0 := hx
  simp only [hm] at this
  have := (abs_le.mp h0).2
  have h4 : 4 * ‖x‖ < ‖x‖^3 := by
    have : 0 < ‖x‖ * (‖x‖^2 - 4) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  nlinarith

lemma ball_sub : Metric.ball (0:E3) (3/5) ⊆ S := by
  intro x hx
  simp only [Metric.mem_ball, dist_zero_right] at hx
  have h0 := (abs_le.mp (coord_le x)).1
  have hm : max ‖x‖ (3/5) = 3/5 := max_eq_right hx.le
  show (max ‖x‖ (3/5))^3 - max ‖x‖ (3/5) - (1/2) * x 0 ≤ 0
  simp only [hm]
  linarith

lemma not_ball (c : E3) (r : ℝ) : S ≠ Metric.closedBall c r := by
  intro h
  have m1 : EuclideanSpace.single (1 : Fin 3) (1:ℝ) ∈ S := by
    simp [S]
    norm_num
  have m2 : EuclideanSpace.single (1 : Fin 3) (-1:ℝ) ∈ S := by
    simp [S]
    norm_num
  have n1 : EuclideanSpace.single (0 : Fin 3) (5/4:ℝ) ∉ S := by
    simp [S]
    norm_num
  have n2 : EuclideanSpace.single (0 : Fin 3) (-3/4:ℝ) ∉ S := by
    simp [S]
    norm_num
  rw [h, Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_three] at m1 m2 n1 n2
  simp [Real.dist_eq, sq_abs] at m1 m2 n1 n2
  have hr : 0 ≤ r := le_trans (sqrt_nonneg _) m1
  rw [Real.sqrt_le_left hr] at m1 m2
  rw [Real.lt_sqrt hr] at n1 n2
  nlinarith


def Φ : ℝ × ℝ ≃ᵐ E2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma Φ_mp : MeasurePreserving Φ volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma Φ_0 (q : ℝ × ℝ) : Φ q 0 = q.1 := by simp [Φ]
lemma Φ_1 (q : ℝ × ℝ) : Φ q 1 = q.2 := by simp [Φ]

lemma Φ_norm (q : ℝ × ℝ) : ‖Φ q‖ = √(q.1^2 + q.2^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Φ_0, Φ_1]
  simp [sq_abs]

lemma section_area (P : AffineSubspace ℝ E3) (h0 : (0:E3) ∈ P)
    (h2 : Module.finrank ℝ P.direction = 2) :
    μHE[2] (S ∩ (P : Set E3)) = ENNReal.ofReal π := by
  set V := P.direction with hV
  have hPV : (P : Set E3) = (V : Set E3) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem h0 x,
      vsub_eq_sub, sub_zero]
  let b : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr h2)
  let G : E2 →ₗᵢ[ℝ] E3 := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hGapp : ∀ y, G y = (b.repr.symm y : E3) := fun y => rfl
  have hrange : Set.range G = (V : Set E3) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hGapp]; exact (b.repr.symm y).2
    · intro hx
      exact ⟨b.repr ⟨x, hx⟩, by rw [hGapp]; simp⟩
  rw [hPV, ← hrange, ← G.isometry.euclideanHausdorffMeasure_preimage,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  set α := G (EuclideanSpace.single 0 1) 0 with hα
  set β := G (EuclideanSpace.single 1 1) 0 with hβ
  have hG : ∀ y : E2, G y 0 = y 0 * α + y 1 * β := by
    intro y
    have hy : y = (y 0) • EuclideanSpace.single (0 : Fin 2) (1:ℝ) + (y 1) • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hy]
    rw [map_add, map_smul, map_smul]
    simp [hα, hβ]
  have hpre : Φ ⁻¹' (G ⁻¹' S) = A2 α β := by
    ext q
    simp only [mem_preimage, S, A2, mem_ofPred_eq, LinearIsometry.norm_map, hG, Φ_norm, Φ_0, Φ_1]
  have hmeas : MeasurableSet (G ⁻¹' S) := (S_closed.preimage G.continuous).measurableSet
  rw [← Φ_mp.measure_preimage hmeas.nullMeasurableSet, hpre]
  apply vol2
  intro θ
  have h1 := coord_le (G (Φ (cos θ, sin θ)))
  rw [LinearIsometry.norm_map, Φ_norm, hG, Φ_0, Φ_1] at h1
  simp only [cos_sq_add_sin_sq, sqrt_one] at h1
  rw [show α * cos θ + β * sin θ = cos θ * α + sin θ * β by ring]
  exact h1

end OMA151087Aux

theorem OMA.solution : type_of% @OMA.S_mo_151087.main := by
  refine ⟨OMA151087Aux.S, ?_, OMA151087Aux.S_convex, ?_, ⟨0, ?_, ENNReal.ofReal Real.pi, ?_⟩, OMA151087Aux.not_ball⟩
  · exact Metric.isCompact_of_isClosed_isBounded OMA151087Aux.S_closed
      (Metric.isBounded_closedBall.subset OMA151087Aux.S_bdd)
  · exact ⟨0, mem_interior.mpr ⟨_, OMA151087Aux.ball_sub, Metric.isOpen_ball, by simp⟩⟩
  · simp [OMA151087Aux.S]; norm_num
  · intro P hP h2
    exact OMA151087Aux.section_area P hP h2

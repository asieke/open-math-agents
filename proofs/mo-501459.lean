import OMAStatements.S_mo_501459

open MeasureTheory
open scoped ENNReal

namespace OMA

private theorem boundedComp_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (u : Lp ℝ 2 ν) (g : BoundedContinuousFunction ℝ ℝ) :
    MemLp (fun x => g (u x)) 2 ν :=
  MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
    (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (u x))

private noncomputable def boundedSin : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ (2 * 1)
    (BoundedContinuousFunction.dist_le_two_norm' fun x => by
      change ‖Real.sin x‖ ≤ (1 : ℝ)
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x)

private theorem sin_not_affine {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (a : Lp ℝ 2 ν) (b : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν)
    (h : ∀ u : Lp ℝ 2 ν, (fun x => Real.sin (u x)) =ᵐ[ν] fun x => a x + b u x) : False := by
  let w : Lp ℝ 2 ν := (memLp_const (Real.pi / 2)).toLp _
  have hw : ∀ᵐ x ∂ν, w x = Real.pi / 2 := MemLp.coeFn_toLp _
  have ha : ∀ᵐ x ∂ν, a x = 0 := by
    have h0 := h 0
    rw [map_zero] at h0
    filter_upwards [h0, (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν))] with x hx hz
    change (0 : Lp ℝ 2 ν) x = 0 at hz
    change Real.sin ((0 : Lp ℝ 2 ν) x) = a x + (0 : Lp ℝ 2 ν) x at hx
    simpa only [hz, Real.sin_zero, add_zero] using hx.symm
  have hww := h (w + w)
  rw [map_add] at hww
  have habsurd : ∀ᵐ x ∂ν, False := by
    filter_upwards [ha, hw, h w, hww, Lp.coeFn_add w w, Lp.coeFn_add (b w) (b w)] with
      x hax hwx hsin hsin₂ hsum hsum₂
    change Real.sin (w x) = a x + b w x at hsin
    change Real.sin ((w + w) x) = a x + (b w + b w) x at hsin₂
    change (w + w) x = w x + w x at hsum
    change (b w + b w) x = b w x + b w x at hsum₂
    have hπ : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [hwx, Real.sin_pi_div_two, hax, zero_add] at hsin
    rw [hsum, hwx, hπ, Real.sin_pi, hax, hsum₂, zero_add, ← hsin] at hsin₂
    norm_num at hsin₂
  exact hν (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp habsurd))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  constructor
  · intro n D _ hD Ω _ μ f hf u
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict D
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hD.measure_lt_top.ne)
    let T : BoundedContinuousFunction ℝ ℝ → Lp ℝ 2 ν :=
      fun g => (boundedComp_memLp u g).toLp _
    let C : ℝ≥0∞ := ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
    have hC : C ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (measure_ne_top ν Set.univ)
    have hT : LipschitzWith C.toNNReal T := by
      intro g h
      dsimp only [T]
      rw [Lp.edist_toLp_toLp, ENNReal.coe_toNNReal hC, edist_dist]
      apply eLpNorm_le_of_ae_bound
      exact Filter.Eventually.of_forall fun x => by
        rw [Pi.sub_apply, ← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (u x)
    exact ⟨T ∘ f, fun ω => MemLp.coeFn_toLp (boundedComp_memLp u (f ω)),
      hT.continuous.comp_aestronglyMeasurable hf⟩
  · intro h
    let D := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict D
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    have hν : ν ≠ 0 := by
      have hpos : 0 < ν Set.univ := by
        exact (Measure.restrict_apply_univ D).symm ▸
          Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one
      exact fun hzero => by simp [hzero] at hpos
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    have hLip : ∀ᵐ _ ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 ν,
        eLpNorm (fun x => Real.sin (u x) - Real.sin (v x)) 2 ν ≤
          ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 ν := by
      refine Filter.Eventually.of_forall fun _ => ⟨1, fun u v => ?_⟩
      rw [ENNReal.ofReal_one, one_mul]
      exact eLpNorm_mono fun x => by
        simpa only [Real.norm_eq_abs] using Real.abs_sin_sub_sin_le (u x) (v x)
    have hlin := h 1 D Metric.isOpen_ball Metric.isBounded_ball PUnit μ (fun _ => boundedSin)
      aestronglyMeasurable_const hLip
    rw [show μ = Measure.dirac PUnit.unit from rfl, ae_dirac_eq] at hlin
    obtain ⟨a, b, hab⟩ := Filter.eventually_pure.mp hlin
    exact sin_not_affine hν a b hab

import OMAStatements.S_arxiv_2106_08084

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace OMA.S_arxiv_2106_08084

theorem norm_setAverage_sub_le_of_volume_fraction {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {g : X → ℝ} {a c : ℝ}
    (hst : s ⊆ t) (ht : μ t ≠ ∞) (hpos : 0 < a * μ.real t)
    (hvol : a * μ.real t ≤ μ.real s) (hg : IntegrableOn g t μ) :
    ‖(⨍ y in s, g y ∂μ) - c‖ ≤ a⁻¹ * (⨍ y in t, ‖g y - c‖ ∂μ) := by
  have hs : μ s ≠ ∞ := ((measure_mono hst).trans_lt ht.lt_top).ne
  have hsz : μ s ≠ 0 := (measureReal_ne_zero_iff hs).1 (hpos.trans_le hvol).ne'
  have hsub : (⨍ y in s, g y - c ∂μ) = (⨍ y in s, g y ∂μ) - c := by
    conv_rhs => rw [← setAverage_const hsz hs c]
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_sub (hg.mono_set hst) (integrableOn_const hs), mul_sub]
  have hint : (∫ y in s, ‖g y - c‖ ∂μ) ≤ ∫ y in t, ‖g y - c‖ ∂μ :=
    setIntegral_mono_set (hg.sub (integrableOn_const ht)).norm
      (Eventually.of_forall fun y => norm_nonneg _) (Eventually.of_forall hst)
  calc
    ‖(⨍ y in s, g y ∂μ) - c‖ = ‖⨍ y in s, g y - c ∂μ‖ := by rw [hsub]
    _ ≤ ⨍ y in s, ‖g y - c‖ ∂μ := by
      simp only [setAverage_eq']
      exact norm_integral_le_integral_norm _
    _ ≤ (a * μ.real t)⁻¹ * (∫ y in t, ‖g y - c‖ ∂μ) := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_le_mul (inv_anti₀ hpos hvol) hint
        (integral_nonneg fun y => norm_nonneg _) (inv_nonneg.mpr hpos.le)
    _ = a⁻¹ * (⨍ y in t, ‖g y - c‖ ∂μ) := by
      simp only [setAverage_eq, smul_eq_mul, mul_inv, mul_assoc]

end OMA.S_arxiv_2106_08084

open OMA.S_arxiv_2106_08084

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hc : MeasurableSet (cube d) := by
    rw [show cube d = ⋂ i : Fin (d + 1), (fun x : Space d => x i) ⁻¹' Icc (0 : ℝ) 1 by
      ext x
      simp [cube]]
    exact MeasurableSet.iInter fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i).measurable measurableSet_Icc
  let g := (cube d).indicator f
  have hg : Integrable g volume := (integrable_indicator_iff hc).2 hf
  have hae : ∀ᵐ x ∂(volume : Measure (Space d)), LebesguePointOnCube f x := by
    filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
      hg.locallyIntegrable] with x hx
    exact hx.comp (Besicovitch.tendsto_filterAt volume x)
  filter_upwards [ae_restrict_of_ae (s := cube d) hae, ae_restrict_mem (μ := volume) hc]
    with x hx hxc
  refine ⟨hx, ?_⟩
  intro E hE hshrink
  obtain ⟨a, r, ha, hr, hEr⟩ := hshrink
  have hrWithin : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall fun n => (hEr n).1⟩
  have hlim : Tendsto (fun n => ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume)
      atTop (𝓝 0) := hx.comp hrWithin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul a⁻¹)
  intro n
  obtain ⟨hrn, hEn, hvol⟩ := hEr n
  have havg : (⨍ y in E n, f y ∂volume) = ⨍ y in E n, g y ∂volume :=
    setAverage_congr_fun (hE n).1
      (Eventually.of_forall fun y hy => (indicator_of_mem ((hE n).2 hy) f).symm)
  have hxval : g x = f x := indicator_of_mem hxc f
  have hball :
      volume.real (closedBall x (r n)) = volume.real (ball x (r n)) :=
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x (r n)
  have hballpos : 0 < volume.real (ball x (r n)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hrn).ne' measure_ball_lt_top.ne
  rw [havg, ← hxval]
  exact norm_setAverage_sub_le_of_volume_fraction (hEn.trans ball_subset_closedBall)
    measure_closedBall_lt_top.ne (hball.symm ▸ mul_pos ha hballpos)
    (hball.symm ▸ hvol) hg.integrableOn

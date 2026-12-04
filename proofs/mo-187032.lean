import OMAStatements.S_mo_187032

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_187032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  classical
  intro h
  let ξ (μ : SignedMeasure unitInterval) : ℝ := if μ univ = 0 then 1 else 0
  have hξ : TimeChangeCondition {u | IsTimeChange u} ξ := by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro u hu _ μ ν heq
    have hfix : u 1 = 1 := (show IsTimeChange u from hu).2.2.1
    have hend : Iic (1 : unitInterval) = univ :=
      eq_univ_of_forall fun t => unitInterval.le_one'
    have hmass : ν univ = μ univ := by
      simpa only [cumulative, hfix, hend] using heq 1
    simpa [ξ, hmass] using hε.le
  have hcont := h {u | IsTimeChange u} (fun _ hu => hu) ξ hξ
  let _ : TopologicalSpace (SignedMeasure unitInterval) := weakStar
  let atom : SignedMeasure unitInterval := VectorMeasure.dirac 0 1
  let scale (c : ℝ) : SignedMeasure unitInterval := c • atom
  have hscale : Continuous scale := by
    apply continuous_induced_rng.mpr
    apply continuous_pi_iff.mpr
    intro f
    change Continuous (fun c : ℝ => ∫ᵛ t, f t ∂<•(c • atom))
    simpa only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, id_eq] using
      (continuous_id.mul_const (∫ᵛ t, f t ∂<•atom))
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hlim : Tendsto (fun n => ξ (scale (c n))) atTop (𝓝 (ξ (scale 0))) :=
    (hcont.comp hscale).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : ξ (scale 0) = 1 := by simp [ξ, scale]
  have hvalues (n : ℕ) : ξ (scale (c n)) = 0 := by
    have hcn : 0 < c n := by dsimp [c]; positivity
    simp [ξ, scale, atom, smul_apply, hcn.ne']
  have hconst : Tendsto (fun n : ℕ => ξ (scale (c n))) atTop (𝓝 (0 : ℝ)) := by
    simp only [hvalues]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hconst
  rw [hzero] at heq
  exact one_ne_zero heq

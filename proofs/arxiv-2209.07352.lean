import OMAStatements.S_arxiv_2209_07352

open scoped ContDiff
open Set Filter Topology MeasureTheory

namespace OMAaux2209

/-- Fundamental theorem of calculus for a function that is only continuous on an
order-connected set `I`: the primitive has the expected derivative within `I`.
Near `z` the set `I` coincides with a compact interval `Icc c d ⊆ I` containing `z`,
which reduces the claim to the one-sided/two-sided FTC on `Icc c d`. -/
lemma hasDerivWithinAt_primitive (I : Set ℝ) (hI : I.OrdConnected) (g : ℝ → ℝ)
    (hg : ContinuousOn g I) (a : ℝ) (ha : a ∈ I) (z : ℝ) (hz : z ∈ I) :
    HasDerivWithinAt (fun u => ∫ x in a..u, g x) (g z) I z := by
  obtain ⟨c, hc, hcz, hcm⟩ : ∃ c ∈ I, c ≤ z ∧ Ici c ∈ 𝓝[I] z := by
    by_cases h : ∃ c ∈ I, c < z
    · obtain ⟨c, hc, hcz⟩ := h
      exact ⟨c, hc, hcz.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hcz)⟩
    · exact ⟨z, hz, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun x hx => not_lt.1 (fun hlt => h ⟨x, hx, hlt⟩))⟩
  obtain ⟨d, hd, hzd, hdm⟩ : ∃ d ∈ I, z ≤ d ∧ Iic d ∈ 𝓝[I] z := by
    by_cases h : ∃ d ∈ I, z < d
    · obtain ⟨d, hd, hzd⟩ := h
      exact ⟨d, hd, hzd.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hzd)⟩
    · exact ⟨z, hz, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun x hx => not_lt.1 (fun hlt => h ⟨x, hx, hlt⟩))⟩
  have hmem : Icc c d ∈ 𝓝[I] z := inter_mem hcm hdm
  have hsub : Icc c d ⊆ I := hI.out hc hd
  have hfact : Fact (z ∈ Icc c d) := ⟨⟨hcz, hzd⟩⟩
  have hint : IntervalIntegrable g volume a z :=
    (hg.mono (hI.uIcc_subset ha hz)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc c d] z) volume :=
    (hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z
  have hcont : ContinuousWithinAt g (Icc c d) z := (hg.mono hsub) z ⟨hcz, hzd⟩
  have key := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc c d) (t := Icc c d)
    hint hmeas hcont
  exact key.mono_of_mem_nhdsWithin hmem

end OMAaux2209

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  by_cases hsub : I.Subsingleton
  · -- degenerate interval (empty or a single point): any derivative works within `I`
    exact ⟨fun _ => 0, contDiffOn_const, fun z hz => HasFDerivWithinAt.of_subsingleton hsub⟩
  · -- genuine interval: take `U z = (∫_a^z V t * t^B dt) / z^(B+1)`
    have hnt : I.Nontrivial := not_subsingleton_iff.1 hsub
    obtain ⟨a, ha⟩ := hnt.nonempty
    have hne : ∀ x ∈ I, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
    have hgs : ContDiffOn ℝ ∞ (fun t => V t * t ^ B) I :=
      hV.mul (contDiff_id.pow B).contDiffOn
    have hW : ∀ z ∈ I, HasDerivWithinAt (fun u => ∫ x in a..u, V x * x ^ B) (V z * z ^ B) I z :=
      fun z hz => OMAaux2209.hasDerivWithinAt_primitive I hI _ hgs.continuousOn a ha z hz
    have hud : UniqueDiffOn ℝ I := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hnt.exists_lt
      refine uniqueDiffOn_convex hI.convex ⟨(x + y) / 2, ?_⟩
      exact interior_maximal (Ioo_subset_Icc_self.trans (hI.out hx hy)) isOpen_Ioo
        ⟨by linarith, by linarith⟩
    have hWs : ContDiffOn ℝ ∞ (fun u => ∫ x in a..u, V x * x ^ B) I := by
      rw [contDiffOn_infty_iff_derivWithin hud]
      refine ⟨fun z hz => (hW z hz).differentiableWithinAt, ?_⟩
      exact hgs.congr (fun z hz => (hW z hz).derivWithin (hud z hz))
    refine ⟨fun x => (∫ t in a..x, V t * t ^ B) / x ^ (B + 1),
      hWs.div (contDiff_id.pow (B + 1)).contDiffOn (fun x hx => pow_ne_zero _ (hne x hx)),
      fun z hz => ?_⟩
    have hcancel : ∀ x ∈ I, (∫ t in a..x, V t * t ^ B) / x ^ (B + 1) * x ^ (B + 1)
        = ∫ t in a..x, V t * t ^ B :=
      fun x hx => div_mul_cancel₀ _ (pow_ne_zero _ (hne x hx))
    exact (hW z hz).congr hcancel (hcancel z hz)

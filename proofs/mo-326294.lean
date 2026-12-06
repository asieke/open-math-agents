import OMAStatements.S_mo_326294

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hp1 hptop hf
  have hp : p ≠ ⊤ := hptop.ne
  have hchoice : ∀ n : ℕ, ∃ g, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (f - g) p volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => hf.exist_eLpNorm_sub_le hp hp1.le (by positivity)
  choose g hgc hgs hgn using hchoice
  refine ⟨g, fun n => ⟨hgc n, (hgs n).of_le (by exact WithTop.coe_le_coe.2 le_top), fun k hk => ?_⟩, ?_⟩
  · have hc : Continuous (iteratedFDeriv ℝ k (g n)) :=
      (hgs n).continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top)
    have hcs : HasCompactSupport (iteratedFDeriv ℝ k (g n)) := (hgc n).iteratedFDeriv k
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
    exact ⟨C, hC⟩
  · have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => bot_le)
      (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hgn n

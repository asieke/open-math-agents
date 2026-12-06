import OMAStatements.S_arxiv_2602_18215

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf' hf''
  obtain ⟨a, ha⟩ : ∃ a, a = f 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = deriv f 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = deriv (deriv f) 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = deriv (deriv (deriv f)) 0 := ⟨_, rfl⟩
  rw [← hd, ← ha]
  have hcf : Continuous f := hf.continuous
  have hcf' : Continuous (deriv f) := hf'.continuous
  have hcf'' : Continuous (deriv (deriv f)) := hf''.continuous
  -- second derivative: first-order expansion
  have hg : Tendsto (fun δ : ℝ => (deriv (deriv f) δ - c - d * δ) / δ) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hf'' 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h
    have h2 := h.sub_const d
    rw [← hd, sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : δ ≠ 0 := hδ
    rw [slope_def_field, ← hc]
    field_simp
    ring
  -- first derivative: second-order expansion
  have h1 : Tendsto (fun δ : ℝ => (deriv f δ - b - c * δ - d * δ ^ 2 / 2) / δ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun δ => deriv (deriv f) δ - c - d * δ)
      (g' := fun δ => 2 * δ) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have := (((hf' x).hasDerivAt.sub (hasDerivAt_const x b)).sub
        ((hasDerivAt_id' x).const_mul c)).sub
        ((((hasDerivAt_id' x).pow 2).const_mul d).div_const 2)
      exact this.congr_deriv (by norm_num; ring)
    · refine Eventually.of_forall fun x => ?_
      have := (hasDerivAt_id' x).pow 2
      exact this.congr_deriv (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : δ ≠ 0 := hδ
      simpa using hδ'
    · have hcont : Continuous (fun δ : ℝ => deriv f δ - b - c * δ - d * δ ^ 2 / 2) := by
        fun_prop
      have := hcont.tendsto 0
      simp only [← hb] at this
      have h0 : b - b - c * 0 - d * 0 ^ 2 / 2 = 0 := by ring
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hcont : Continuous (fun δ : ℝ => δ ^ 2) := by fun_prop
      have := hcont.tendsto 0
      have h0 : (0 : ℝ) ^ 2 = 0 := by ring
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have := hg.div_const 2
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : δ ≠ 0 := hδ
      field_simp
  -- the function: third-order expansion
  have h0 : Tendsto (fun δ : ℝ => (f δ - a - b * δ - c * δ ^ 2 / 2 - d * δ ^ 3 / 6) / δ ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun δ => deriv f δ - b - c * δ - d * δ ^ 2 / 2)
      (g' := fun δ => 3 * δ ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have := ((((hf x).hasDerivAt.sub (hasDerivAt_const x a)).sub
        ((hasDerivAt_id' x).const_mul b)).sub
        ((((hasDerivAt_id' x).pow 2).const_mul c).div_const 2)).sub
        ((((hasDerivAt_id' x).pow 3).const_mul d).div_const 6)
      exact this.congr_deriv (by norm_num; ring)
    · refine Eventually.of_forall fun x => ?_
      have := (hasDerivAt_id' x).pow 3
      exact this.congr_deriv (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : δ ≠ 0 := hδ
      positivity
    · have hcont : Continuous (fun δ : ℝ => f δ - a - b * δ - c * δ ^ 2 / 2 - d * δ ^ 3 / 6) := by
        fun_prop
      have := hcont.tendsto 0
      simp only [← ha] at this
      have h0 : a - a - b * 0 - c * 0 ^ 2 / 2 - d * 0 ^ 3 / 6 = 0 := by ring
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hcont : Continuous (fun δ : ℝ => δ ^ 3) := by fun_prop
      have := hcont.tendsto 0
      have h0 : (0 : ℝ) ^ 3 = 0 := by ring
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have := h1.div_const 3
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : δ ≠ 0 := hδ
      field_simp
  -- assemble
  have key := ((hg.sub (h1.const_mul 2)).add (h0.const_mul 2)).const_add (d / 3)
  have hz : d / 3 + (0 - 2 * 0 + 2 * 0) = d / 3 := by ring
  rw [hz] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : δ ≠ 0 := hδ
  field_simp
  ring

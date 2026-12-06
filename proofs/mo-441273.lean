import OMAStatements.S_mo_441273

open scoped ContDiff
open Filter Topology

lemma st_iter_bound (n : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ B := by
  have hc : Continuous (iteratedDeriv n Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B0| + 1, by positivity, fun x => ?_⟩
  by_cases h1 : x < 0
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp <;> positivity
  by_cases h2 : 1 < x
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp <;> positivity
  have := hB0 x ⟨by linarith, by linarith⟩
  linarith [le_abs_self B0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro hmain
  obtain ⟨C, hCpos, hC⟩ := hmain 1 one_pos (fun v t => Real.smoothTransition (v + 1 - t)) (by
    refine ⟨fun v => ?_, fun t => ?_, fun v t _ h => ?_, fun v t h => ?_, fun n => ?_⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · exact Real.smoothTransition.one_of_one_le (by linarith)
    · exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · obtain ⟨B, hBpos, hB⟩ := st_iter_bound n
      refine ⟨B, hBpos, fun v t => ?_⟩
      have := iteratedDeriv_comp_const_sub n Real.smoothTransition (v + 1)
      simp only [one_pow, div_one]
      rw [this, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hB _)
  have hzero : ∀ s, deriv Real.smoothTransition s = 0 := by
    intro s
    have key : ∀ v : ℝ, 1 < v → ‖deriv Real.smoothTransition s‖ ≤ C / v := by
      intro v hv
      have := hC v (v + 1 - s) hv
      have e : (fun x => Real.smoothTransition (x + 1 - (v + 1 - s))) =
          fun x => Real.smoothTransition (x + (s - v)) := by
        funext x; congr 1; ring
      rw [e, deriv_comp_add_const] at this
      rwa [show v + (s - v) = s by ring] at this
    by_contra hne
    have hpos : 0 < ‖deriv Real.smoothTransition s‖ := norm_pos_iff.mpr hne
    set d := ‖deriv Real.smoothTransition s‖
    have hv : 1 < 2 * C / d + 1 := by have : 0 < 2 * C / d := by positivity
                                      linarith
    have := key _ hv
    rw [le_div_iff₀ (by linarith)] at this
    have : d * (2 * C / d) = 2 * C := by field_simp
    nlinarith
  have hconst := is_const_of_deriv_eq_zero
    (Real.smoothTransition.contDiff (n := 1).differentiable (by norm_num)) hzero 0 1
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at hconst
  norm_num at hconst

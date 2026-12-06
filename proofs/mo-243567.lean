import OMAStatements.S_mo_243567

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  have hQ : Measurable Q := Q.continuous.measurable
  have hS : MeasurableSet {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} := by
    have : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)}
        = ⋃ R : ℕ, ⋂ n : ℕ, {y | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨⌈∑' i, (y i)^2⌉₊, fun n => ?_⟩
        calc ∑ i ∈ Finset.range n, (y i)^2 ≤ ∑' i, (y i)^2 :=
              h.sum_le_tsum _ (fun i _ => sq_nonneg _)
          _ ≤ _ := Nat.le_ceil _
      · rintro ⟨R, hR⟩
        exact summable_of_sum_range_le (fun i => sq_nonneg _) hR
    rw [this]
    refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => ?_
    exact measurableSet_le (by fun_prop) measurable_const
  have hA : ∀ R n : ℕ, MeasurableSet {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    intro R n
    exact measurableSet_le (by fun_prop) measurable_const
  rw [MeasureTheory.Measure.map_apply hQ hS]
  have key : ∀ R : ℕ, (⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)})
      = μ (⋂ n : ℕ, {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)}) := by
    intro R
    symm
    refine Antitone.measure_iInter ?_ (fun n => (hA R n).nullMeasurableSet)
      ⟨0, MeasureTheory.measure_ne_top _ _⟩
    intro a b hab x hx
    have hx' : ∑ i ∈ Finset.range b, (Q x i)^2 ≤ (R : ℝ) := hx
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hab) (fun i _ _ => sq_nonneg _)) hx'
  simp_rw [key]
  have hmono : Monotone (fun R : ℕ => ⋂ n : ℕ, {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)}) := by
    intro a b hab x hx
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx ⊢
    intro n
    exact (hx n).trans (by exact_mod_cast hab)
  rw [← hmono.measure_iUnion]
  have : (Q ⁻¹' {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)})
      = ⋃ R : ℕ, ⋂ n : ℕ, {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨⌈∑' i, (Q x i)^2⌉₊, fun n => ?_⟩
      calc ∑ i ∈ Finset.range n, (Q x i)^2 ≤ ∑' i, (Q x i)^2 :=
            h.sum_le_tsum _ (fun i _ => sq_nonneg _)
        _ ≤ _ := Nat.le_ceil _
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg _) hR
  rw [this]

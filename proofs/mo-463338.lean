import OMAStatements.S_mo_463338

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  let s : Set (Fin d → ℝ) := {x | ‖x‖ ≤ 1 ∧
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
  change interior s = ∅ ∧ volume s = 0
  let V := Submodule.span ℝ (Set.range v)
  have hdim : Module.finrank ℝ V ≤ n := by
    simpa only [V, Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := ℝ) v)
  have hproper : V ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
    exact (Nat.not_le_of_lt hnd) hdim
  have hsubset : s ⊆ (V : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, rfl⟩
    exact V.sum_mem fun i _ => V.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)
  have hvolume : volume s = 0 :=
    measure_mono_null hsubset (Measure.addHaar_submodule volume V hproper)
  exact ⟨(isOpen_interior.measure_eq_zero_iff volume).mp
    (measure_mono_null interior_subset hvolume), hvolume⟩

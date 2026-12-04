import OMAStatements.S_mo_427978

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hpreimage (i : Fin k) : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = c i := by
    have hmem : c i ∈ Set.Icc (f 0) (f 1) := ⟨(hlo i).le, (hhi i).le⟩
    exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf hmem
  choose a ha hfa using hpreimage
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, ?_⟩
  intro i j hij
  apply lt_of_not_ge
  intro hji
  have hle := hm (ha j) (ha i) hji
  rw [hfa j, hfa i] at hle
  exact (not_le_of_gt (hc hij)) hle

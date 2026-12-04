import OMAStatements.S_mo_332592

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha _ hε
  dsimp only
  have hE : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    change (x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε) ↔
      x ∈ Set.Icc 0 (min 1 (a + ε))
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨_, hya⟩, hdist⟩
      have hxa : x ≤ a + ε := by
        linarith [le_abs_self (x - y)]
      exact ⟨hx0, le_min hx1 hxa⟩
    · rintro ⟨hx0, hx⟩
      have hx1 : x ≤ 1 := hx.trans (min_le_left _ _)
      have hxa : x ≤ a + ε := hx.trans (min_le_right _ _)
      refine ⟨⟨hx0, hx1⟩, min x a, ⟨le_min hx0 ha, min_le_right _ _⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left x a))]
      by_cases h : x ≤ a
      · rwa [min_eq_left h, sub_self]
      · rw [min_eq_right (le_of_not_ge h)]
        linarith
  exact ⟨hE, by rw [hE, Real.volume_Icc, sub_zero]⟩

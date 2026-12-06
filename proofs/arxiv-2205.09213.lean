import OMAStatements.S_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have h1 := h 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (by simp) ?_ one_pos ?_
  · have h2 := h1.2.1
    have h3 : OMA.S_arxiv_2205_09213.Bplus 1 1 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [OMA.S_arxiv_2205_09213.Bplus]
    rw [h3] at h2
    have := h2.2 (x := Finsupp.single 0 1) (by simp)
    simp at this
  · rw [spectrum.one_eq]
    simp [IsGreatest, upperBounds]
  · have : (insert 0 {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) = {0} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨i, j, hij, _⟩)
        · exact h
        · exact absurd (Subsingleton.elim i j) hij
      · intro h; exact Or.inl h
    rw [this]
    simp [IsGreatest, upperBounds]

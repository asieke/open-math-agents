import OMAStatements.S_mo_336378

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hdenom : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (div_pos (pow_pos hε 2) hdenom)
  refine ⟨N, ?_⟩
  intro i j hi hj
  apply (sq_lt_sq₀ (hh i j) hε.le).mp
  calc
    (dh i j) ^ 2 ≤ d₀ i j * d₁ i j := hint i j
    _ ≤ d₀ i j * M := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
    _ ≤ d₀ i j * (M + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (h₀ i j)
    _ < ε ^ 2 := (lt_div_iff₀ hdenom).mp (hN i j hi hj)

import OMAStatements.S_mo_315142

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho ρ
  have h1 : ∀ i, w (even i) = even (σ i) - (2:ℚ) • (if ne i then even (σ i) else 0) := by
    intro i; rw [he i]; split_ifs <;> module
  have h2 : ∀ j, w (odd j) = odd (τ j) - (2:ℚ) • (if no j then odd (τ j) else 0) := by
    intro j; rw [ho j]; split_ifs <;> module
  have hs1 : w (∑ i, even i) = (∑ i, even i) - (2:ℚ) • ∑ i, (if ne i then even (σ i) else 0) := by
    rw [map_sum]; simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp σ even]
  have hs2 : w (∑ j, odd j) = (∑ j, odd j) - (2:ℚ) • ∑ j, (if no j then odd (τ j) else 0) := by
    rw [map_sum]; simp only [h2]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp τ odd]
  show w ((1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j)) = _
  rw [map_smul, map_sub, hs1, hs2]
  module

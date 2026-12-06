import OMAStatements.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hu : IsUnit (⟨1 + ((2:ℕ) : ℤ) ^ 2 * (-2), ((2:ℕ) : ℤ) ^ 2 * 1⟩ : ℤ√(3:ℤ)) := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit]
    have : Zsqrtd.norm (⟨1 + ((2:ℕ) : ℤ) ^ 2 * (-2), ((2:ℕ) : ℤ) ^ 2 * 1⟩ : ℤ√(3:ℤ)) = 1 := by
      simp [Zsqrtd.norm_def]
    rw [this]; exact isUnit_one
  have hsq : Squarefree (3:ℤ) := by
    have : Squarefree (3:ℕ) := by
      decide +kernel
    exact Int.squarefree_natCast.mpr this
  obtain ⟨a, b, hX, _⟩ := (h 2 2 3 (-2) 1 Nat.prime_two (le_refl _) hsq).1 hu
  norm_num at hX
  omega

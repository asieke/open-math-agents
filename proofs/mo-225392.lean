import OMAStatements.S_mo_225392

open OMA.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  have hinter : upper ∩ lower = torus := by
    ext m
    change (m.det = 1 ∧ m 1 0 = 0) ∧ (m.det = 1 ∧ m 0 1 = 0) ↔
      m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0
    constructor
    · rintro ⟨⟨hdet, h10⟩, ⟨_, h01⟩⟩
      exact ⟨hdet, h10, h01⟩
    · rintro ⟨hdet, h10, h01⟩
      exact ⟨⟨hdet, h10⟩, ⟨hdet, h01⟩⟩
  refine ⟨hinter, ?_, ?_⟩
  · intro heq
    have hu : (!![1, 1; 0, 1] : Mat) ∈ upper := by
      norm_num [upper, Matrix.det_fin_two_of]
    have hl : (!![1, 1; 0, 1] : Mat) ∈ lower := heq ▸ hu
    norm_num [lower] at hl
  · intro t ht
    rw [hinter]
    simp [torus, Matrix.det_fin_two_of, mul_inv_cancel₀ ht]

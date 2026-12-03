import OMAStatements.S_mo_443967

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  have hker : commutator G ≤ χ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    intro z hz
    obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.mp hz
    apply MonoidHom.mem_ker.mpr
    simp only [commutatorElement_def, map_mul, map_inv]
    rw [mul_comm (χ x) (χ y), mul_assoc (χ y) (χ x) (χ x)⁻¹]
    simp
  exact MonoidHom.mem_ker.mp (hker hg)

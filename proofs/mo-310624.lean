import OMAStatements.S_mo_310624

theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by
  intro X Y Z _ _ _ B x₁ x₂ y₁ y₂
  rw [map_add B, AddMonoidHom.add_apply, map_add (B x₁), map_add (B x₂)]
  simp only [add_assoc]

import OMAStatements.S_mo_241877

open OMA.S_mo_241877

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> simp [coneD, map_add, hd]
  · intro x
    apply Prod.ext <;> simp [coneD, coneH, ← add_assoc]
  · intro x
    simp [coneD]

import OMAStatements.S_mo_346952

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  let M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0)) := ⊥
  obtain ⟨L, Γ, H, _, _, ⟨e⟩⟩ := h 0 M
  let : Group L.carrier := L.group
  let : TopologicalSpace L.carrier := L.topologicalSpace
  let x := e.symm (Quotient.mk (OMA.S_mo_346952.DoubleCosetSetoid Γ H) 1)
  exact x.property

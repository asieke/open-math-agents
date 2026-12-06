import OMAStatements.S_mo_223444

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), ?_⟩
  intro i j
  simp [Module.Basis.reindex_apply, Module.Basis.smulTower_apply, Algebra.smul_def,
    Algebra.commutes]

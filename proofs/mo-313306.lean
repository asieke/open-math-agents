import OMAStatements.S_mo_313306

open OMA.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : Plane →ₗ[ℚ] Plane :=
    { toFun := fun x => (x.1 + x.2, x.1 + 2 * x.2)
      map_add' := by
        intro x y
        apply Prod.ext <;> simp <;> ring
      map_smul' := by
        intro c x
        apply Prod.ext <;> simp [smul_eq_mul] <;> ring }
  have hRange : LinearMap.range d = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro p
    refine ⟨(2 * p.1 - p.2, p.2 - p.1), ?_⟩
    apply Prod.ext
    · change (2 * p.1 - p.2) + (p.2 - p.1) = p.1
      ring
    · change (2 * p.1 - p.2) + 2 * (p.2 - p.1) = p.2
      ring
  have hAxis : 0 < Module.finrank ℚ axis := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨(1, 0), LinearMap.mem_ker.mpr rfl⟩, ?_⟩
    intro h
    exact one_ne_zero (congrArg (fun x : axis => x.val.1) h)
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [d]
  · norm_num [d]
  · norm_num [d]
  · norm_num [d]
  · rw [hRange, top_inf_eq]
    exact hAxis
  · rw [hRange, Module.finrank_zero_of_subsingleton]
    exact hAxis

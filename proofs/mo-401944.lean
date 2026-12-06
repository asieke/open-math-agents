import OMAStatements.S_mo_401944

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  refine ⟨AddMonoidHom.inl ℝ ℝ, (AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ), ?_, ?_,
    fun x => rfl, fun x => rfl, fun p => eq_bot_or_eq_top p, fun x v => ⟨rfl, rfl⟩, ?_⟩
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, (0 : ℝ)))
    exact contDiff_id.prodMk contDiff_const
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, x))
    exact contDiff_id.prodMk contDiff_id
  · intro h
    have hm : ((1 : ℝ), (0 : ℝ)) ∈ Set.range (AddMonoidHom.inl ℝ ℝ) := ⟨1, rfl⟩
    rw [h] at hm
    obtain ⟨y, hy⟩ := hm
    simp only [AddMonoidHom.prod_apply, AddMonoidHom.id_apply, Prod.mk.injEq] at hy
    linarith [hy.1, hy.2]

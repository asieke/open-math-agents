import OMAStatements.S_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ :=
    Quotient.lift f (fun x y hxy => hf x y (connectedComponent_eq_iff_mem.mp hxy))
  have hcomp : f = g ∘ (ConnectedComponents.mk : X → ConnectedComponents X) := rfl
  rw [hcomp, Set.range_comp, ConnectedComponents.range_coe, Set.image_univ]
  exact Set.finite_range g

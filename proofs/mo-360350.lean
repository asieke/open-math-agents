import OMAStatements.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  let i : Fin (k + 1) := 0
  exact ⟨LinearMap.single A (fun _ : Fin (k + 1) => A) i, LinearMap.proj i,
    LinearMap.proj_comp_single_same A (fun _ : Fin (k + 1) => A) i⟩

import OMAStatements.S_mo_92455

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{
    toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
    invFun := fun pq => pq.1.prodMk pq.2
    left_inv := ?_
    right_inv := ?_
  }, ?_⟩
  · intro p
    exact ContinuousMap.ext (fun t => rfl)
  · intro pq
    exact Prod.ext (ContinuousMap.ext (fun t => rfl)) (ContinuousMap.ext (fun t => rfl))
  · intro p t
    rfl

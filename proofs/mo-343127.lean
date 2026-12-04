import OMAStatements.S_mo_343127

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Prod.ext
    · change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
      ac_rfl
    · rfl
  · intro x
    apply Prod.ext
    · change (x.1 + x.2) + x.2 = x.1
      exact CharTwo.add_cancel_right x.1 x.2
    · rfl
  · intro x
    rfl
  · intro x hy
    apply Prod.ext
    · change x.1 + x.2 = x.1
      rw [hy, add_zero]
    · rfl
  · intro x hy h
    have hfirst := congrArg Prod.fst h
    change x.1 + x.2 = x.1 at hfirst
    have hzero : x.2 = 0 := add_left_cancel (hfirst.trans (add_zero x.1).symm)
    exact one_ne_zero (hy.symm.trans hzero)

import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · intro p q h
    have hfirst := congrArg Prod.fst h
    have hsecond := congrArg Prod.snd h
    exact Prod.ext hfirst (neg_inj.mp hsecond)
  · intro x y hcircle
    refine ⟨by simpa only [neg_sq] using hcircle, ?_⟩
    constructor
    · intro hfixed
      have hy : y = 0 := by linarith only [hfixed]
      have hx : x ^ 2 = 1 := by simpa [hy] using hcircle
      exact ⟨sq_eq_one_iff.mp hx, hy⟩
    · rintro ⟨_, rfl⟩
      exact neg_zero

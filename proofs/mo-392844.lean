import OMAStatements.S_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  constructor
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨ContinuousLinearMap.smulRight (ContinuousLinearMap.id R R) x, fun m => ?_⟩
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul, hx,
      ← map_smul, smul_eq_mul, mul_one]
  · intro h
    have : Subsingleton (H d) := h d (Nat.pos_iff_ne_zero.mp hd)
    have : Subsingleton ℤ_[p] := topPD.symm.toEquiv.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : ℤ_[p]) 1)

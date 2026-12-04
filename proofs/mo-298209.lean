import OMAStatements.S_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have hgap :
      F (w * a + (1 - w) * b) - (w * F a + (1 - w) * F b) =
        w * (1 - w) * (a - b) ^ 2 / 2 := by
    dsimp [F]
    ring
  refine ⟨hgap, ?_⟩
  rw [hgap]
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  exact div_pos (mul_pos (mul_pos hw (sub_pos.mpr hw')) hsq) (by norm_num)

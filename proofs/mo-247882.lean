import OMAStatements.S_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  constructor
  · intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    have square_sub_le_one (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
        (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : (a - b) ^ 2 ≤ 1 := by
      have hupper : 0 ≤ 1 - (a - b) := by linarith only [ha1, hb0]
      have hlower : 0 ≤ 1 + (a - b) := by linarith only [ha0, hb1]
      nlinarith only [mul_nonneg hupper hlower]
    calc
      (x - u) ^ 2 + (y - v) ^ 2 ≤ (1 : ℝ) + 1 :=
        add_le_add (square_sub_le_one x u hx0 hx1 hu0 hu1)
          (square_sub_le_one y v hy0 hy1 hv0 hv1)
      _ = 2 := by norm_num
  · norm_num

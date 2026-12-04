import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  let K := C * A
  have hK : 0 ≤ K := mul_nonneg hC hA.le
  have hden : 0 < 2 * (K + 1) := by linarith
  let e := min 1 (B / (2 * (K + 1)))
  have he : 0 < e := lt_min (by norm_num) (div_pos hB hden)
  have he_one : e ≤ 1 := min_le_left _ _
  have he_div : e ≤ B / (2 * (K + 1)) := min_le_right _ _
  have he_sq : e ^ 2 ≤ e := by
    calc
      e ^ 2 = e * e := pow_two e
      _ ≤ e * 1 := mul_le_mul_of_nonneg_left he_one he.le
      _ = e := mul_one e
  have hsmall : K * e ^ 2 < B := by
    calc
      K * e ^ 2 ≤ K * e := mul_le_mul_of_nonneg_left he_sq hK
      _ ≤ K * (B / (2 * (K + 1))) := mul_le_mul_of_nonneg_left he_div hK
      _ = (K * B) / (2 * (K + 1)) := (mul_div_assoc _ _ _).symm
      _ < B := (div_lt_iff₀ hden).2 (by nlinarith [mul_nonneg hK hB.le])
  refine ⟨e, he, ?_⟩
  change K * e ^ 4 < B * e ^ 2
  calc
    K * e ^ 4 = (K * e ^ 2) * e ^ 2 := by ring
    _ < B * e ^ 2 := mul_lt_mul_of_pos_right hsmall (pow_pos he 2)

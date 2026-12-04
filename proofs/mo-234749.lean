import OMAStatements.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have expand_product (P Q R S : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
      (s • P + t • R) * (s • Q + t • S) =
        (s * s) • (P * Q) + (s * t) • (P * S + R * Q) + (t * t) • (R * S) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
      mul_comm t s, add_assoc]
    rw [add_left_comm ((s * t) • (R * Q)) ((s * t) • (P * S))]
  have interpolation_iff (t : ℝ) :
      ((1 - t) • A + t • C) * ((1 - t) • B + t • D) =
        ((1 - t) • B + t • D) * ((1 - t) • A + t • C) ↔
      ((1 - t) * t) • (A * D + C * B) = ((1 - t) * t) • (B * C + D * A) := by
    rw [expand_product A B C D, expand_product B A D C, hAB, hCD]
    constructor
    · intro h
      exact add_left_cancel (add_right_cancel h)
    · intro h
      rw [h]
  constructor
  · intro h
    have half_ne_zero : (1 - (1 / 2 : ℝ)) * (1 / 2) ≠ 0 := by norm_num
    exact (smul_right_injective _ half_ne_zero) ((interpolation_iff (1 / 2)).mp (h (1 / 2)))
  · intro h t
    exact (interpolation_iff t).mpr (congrArg (((1 - t) * t) • ·) h)

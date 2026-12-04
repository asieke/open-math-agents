import OMAStatements.S_mo_460581

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hsymm : P.transpose = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hmul : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (a ^ 2) * h
    · linear_combination (a * b) * h
    · linear_combination (a * b) * h
    · linear_combination (b ^ 2) * h
  refine ⟨hsymm, ?_, ?_⟩
  · rw [hmul, hmul, sub_self]
  · intro v
    calc
      0 ≤ (a * v 0 + b * v 1) ^ 2 := sq_nonneg _
      _ = _ := by
        simp [P, Fin.sum_univ_two]
        ring

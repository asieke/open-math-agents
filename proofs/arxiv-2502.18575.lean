import OMAStatements.S_arxiv_2502_18575

namespace OMA.S_arxiv_2502_18575

theorem trace_diagonal_cube {n : ℕ} (d : Fin n → ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (Matrix.diagonal d * A ^ 3) =
      ∑ i, d i * ∑ j, (∑ k, A i k * A k j) * A j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  simp only [pow_succ A 2, pow_two A, Matrix.mul_apply]

end OMA.S_arxiv_2502_18575

open OMA.S_arxiv_2502_18575

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp only
  have h₂ : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
  have h₃ : (1 + s ^ 2 + (s ^ 2) ^ 2 : ℚ) ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff h₂, trace_diagonal_cube]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fundamentalGenerator,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, mul_zero,
      mul_one, zero_add, add_zero]
    ring
  · rw [div_eq_iff h₃, trace_diagonal_cube]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, adjointGenerator,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, mul_zero,
      mul_one, zero_add, add_zero]
    ring

import OMAStatements.S_mo_237490

open OMA.S_mo_237490 (weighted)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  let d : Fin 2 → ℝ := ![2, 3]
  let u : Fin 2 → ℂ := ![1, -1]
  let v : Fin 2 → ℂ := ![-1, 1]
  have hu (a : Fin 2 → ℂ) (ha : ∀ i, a i * star (a i) = 1) :
      Matrix.diagonal a * (Matrix.diagonal a).conjTranspose = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext ha)
  have hc : (Matrix.diagonal u).charpoly = (Matrix.diagonal v).charpoly := by
    simp only [Matrix.charpoly_diagonal, Fin.prod_univ_two, u, v,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_comm _ _
  have hw := h 2 d (by norm_num [d, Fin.forall_fin_two]) (Matrix.diagonal u)
    (Matrix.diagonal v) (hu u (by simp [u, Fin.forall_fin_two]))
    (hu v (by simp [v, Fin.forall_fin_two])) hc
  have ht : (weighted d (Matrix.diagonal u)).trace =
      (weighted d (Matrix.diagonal v)).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hw]
  have hr := congrArg Complex.re ht
  norm_num [Matrix.trace, Fin.sum_univ_two, weighted, d, u, v,
    Complex.add_re, Complex.mul_re] at hr

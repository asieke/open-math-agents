import OMAStatements.S_mo_331472

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  unfold OMA.S_mo_331472.divisorPolynomial
  refine ⟨Polynomial.monic_prod_X_sub_C z Finset.univ, ?_, ?_⟩
  · intro σ
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]

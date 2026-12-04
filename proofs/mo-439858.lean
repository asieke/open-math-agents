import OMAStatements.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hEval
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · exact fun h => hP ((MvPolynomial.rename_eq_zero_iff_of_injective P e.injective).mp h)
  · intro z
    rw [MvPolynomial.eval_rename]
    exact hEval z

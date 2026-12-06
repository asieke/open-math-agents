import OMAStatements.S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) (fun _ => 1)
    (fun h0 => by simpa using congrFun h0 0)
    (by simp [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five]; norm_num)
  apply hi
  fin_cases i <;>
    simp [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five, MvPolynomial.pderiv_X]

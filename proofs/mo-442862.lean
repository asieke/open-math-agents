import OMAStatements.S_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hNonneg
  have hVConst : ∀ s t, V s = V t :=
    is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) (fun t => (hV t).deriv)
  have hVZero : ∀ t, V t = 0 := fun t =>
    (hVConst t 0).trans (hNonneg 0 le_rfl)
  refine ⟨hVZero, is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt) ?_⟩
  exact fun t => (hY t).deriv.trans (hVZero t)

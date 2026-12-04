import OMAStatements.S_mo_242862

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  apply integral_eq_const
  filter_upwards [h] with x hx
  simp [hx]

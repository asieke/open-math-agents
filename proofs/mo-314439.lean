import OMAStatements.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB hbounds
  constructor
  · intro x hx
    change d p x < r / B at hx
    change d' p x < r
    exact lt_of_le_of_lt (hbounds p x).2 ((lt_div_iff₀' hB).mp hx)
  · intro x hx
    change d' p x < r at hx
    change d p x < r / A
    exact (lt_div_iff₀' hA).mpr (lt_of_le_of_lt (hbounds p x).1 hx)

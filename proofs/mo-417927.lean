import OMAStatements.S_mo_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB _ hmax hg hlap hpde x
  refine (hmax x).trans ?_
  by_contra! h
  have hneg : f x₀ * (g x₀ - f x₀) < 0 :=
    mul_neg_of_pos_of_neg (hB.trans_lt h) (sub_neg.mpr (hg.trans_lt h))
  have hnonneg : 0 ≤ f x₀ * (g x₀ - f x₀) := by
    calc
      0 ≤ lap x₀ := hlap
      _ ≤ g x₀ * f x₀ - (f x₀)^2 := hpde
      _ = f x₀ * (g x₀ - f x₀) := by ring
  exact (not_lt_of_ge hnonneg) hneg

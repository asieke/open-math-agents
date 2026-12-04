import OMAStatements.S_mo_250304

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc
    _ ≤ ∑ j : Fin k, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [hv.norm_eq_one j, one_pow] using
        hu.sum_inner_products_le (v j) (s := Finset.univ)
    _ = k := by simp

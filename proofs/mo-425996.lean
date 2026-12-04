import OMAStatements.S_mo_425996

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  calc
    (∑ k, χ t * (χ k * f (k + t))) = ∑ k, χ (k + t) * f (k + t) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hχ k t, ← mul_assoc, mul_comm (χ t) (χ k)]
    _ = ∑ k, χ k * f k := Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)

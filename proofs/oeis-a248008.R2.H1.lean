import OMAReductions.R_oeis_a248008_R2

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := by
  intro n D h cop hd
  refine ⟨D - n, Nat.sub_pos_of_lt h, ?_⟩
  rw [Nat.sub_add_cancel h.le, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_sub_self_left h.le).2 cop)]
  exact dvd_mul_of_dvd_right hd _

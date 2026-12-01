import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

/-! The harmonic sum bounds the logarithm from above. -/

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div] using
    log_add_one_le_harmonic n

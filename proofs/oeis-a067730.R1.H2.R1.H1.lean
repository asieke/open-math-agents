import OMAReductions.R_oeis_a067730_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R1.H1 := by
  intro m k hm hcard
  exact OMA.R_oeis_a067730_R1_H2_R1.sparse hm hcard

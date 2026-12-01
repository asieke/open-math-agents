import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H2 := by
  intro V _ _ G hG
  exact OMA.R_opg_unfriendly_partitions_R1_H2_R1.all_infinite_degree G hG

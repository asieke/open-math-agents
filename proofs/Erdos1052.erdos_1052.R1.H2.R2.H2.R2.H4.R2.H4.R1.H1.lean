import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R2_H4_R1

/-! The prime-power product criterion for unitary perfect numbers. -/

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R2_H4_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, prod_eq_two_mul h⟩
  · rintro ⟨hpos, hprod⟩
    rw [← sum_udiv_eq_prod hpos.ne', sum_udiv_eq_sum_proper_add hpos.ne'] at hprod
    exact ⟨by omega, hpos⟩

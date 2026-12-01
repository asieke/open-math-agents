import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R1_H1_R1

/-! A divisor of (11^{512}+1) congruent to two modulo three rules out this case. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS he _ _ ha _ _ _
  exfalso
  have hmem : 11 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h
    simp [h] at he
  have hpow : 11 ^ 512 + 1 ∣ 2 * n := ud_pow_add_one_dvd hn hmem he
  have hd : 1578535964835518545627495431146947018052208210150401 ∣ 11 ^ 512 + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact ledger3_kill hn hS (by decide) (by decide) ha (hd.trans hpow)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

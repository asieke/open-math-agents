import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

/-! Cross-divisibility for prime-power factors of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro n hn q hq
  let Q := q ^ n.factorization q
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let R := ∏ p ∈ n.primeFactors.erase q, f p
  change Q ∣ R ∧ 1 + Q ∣ 2 * (n / Q)
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hQ : Q ∣ n := Nat.ordProj_dvd n q
  have hsplit : (1 + Q) * R = Q * (2 * (n / Q)) := calc
    (1 + Q) * R = ∏ p ∈ n.primeFactors, f p :=
      Finset.mul_prod_erase n.primeFactors f (Finset.mem_erase.mp hq).2
    _ = 2 * n := hsum
    _ = Q * (2 * (n / Q)) := by rw [Nat.mul_left_comm Q 2, Nat.mul_div_cancel' hQ]
  have hcop : Q.Coprime (1 + Q) := by simp
  exact ⟨hcop.dvd_of_dvd_mul_left ⟨_, hsplit⟩,
    hcop.symm.dvd_of_dvd_mul_left ⟨_, hsplit.symm⟩⟩

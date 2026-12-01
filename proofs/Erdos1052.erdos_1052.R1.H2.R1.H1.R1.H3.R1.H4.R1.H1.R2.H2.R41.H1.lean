import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41

/-! The exponent of two and prime-power residues for unitary perfect numbers prime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41.H1 := by
  intro n hn h3
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    change p ∈ n.primeFactors.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, h⟩
    · rintro ⟨hp, hodd, hsq⟩
      have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩, hodd, hsq⟩
  have hbranch := branch_none hn hS h3
  refine ⟨Nat.even_iff.mpr hbranch.1, le_trans (by decide : 50 ≤ 125) (lower_bound hn hS h3), ?_⟩
  intro p hp _
  have h0 : p % 3 ≠ 0 := fun hz =>
    h3 ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hp))
  by_cases h1 : p % 3 = 1
  · exact pmod_one h1
  · have h2 : p % 3 = 2 := by omega
    exact pmod_two_even h2 (hbranch.2.2.2.1 p hp h2)

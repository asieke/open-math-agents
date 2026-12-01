import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1

/-! Divisibility and valuation identities for the odd part of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H2 := by
  intro n hn S _ _ _ ha _ _ hsum _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · let a := padicValNat 2 n
    have heven : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
    have hcop : (1 + 2 ^ a).Coprime 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      omega
    apply (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left
    change 1 + 2 ^ a ∣ 2 ^ (a + 1) * (n / 2 ^ a)
    rw [pow_succ', Nat.mul_assoc, Nat.mul_div_cancel' (pow_padicValNat_dvd : 2 ^ a ∣ n)]
    simpa only [Nat.add_comm] using seed_dvd_two_mul hn ha
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hsum
  · intro q hq r hr hr2 hd
    have hqmem := Finset.mem_of_mem_erase hq
    have hshift : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← prod_eq_two_mul_up hn]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqmem
    have hrn := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left
      (hd.trans hshift)
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩, ?_⟩
    rintro rfl
    have hpow : r ∣ r ^ n.factorization r :=
      Nat.dvd_ordProj_of_dvd hn.2.ne' hr (Nat.dvd_of_mem_primeFactors hqmem)
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)

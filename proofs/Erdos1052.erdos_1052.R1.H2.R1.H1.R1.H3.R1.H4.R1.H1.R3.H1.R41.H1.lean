import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hS : ∀ p, p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n) ↔
      p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    constructor
    · intro hp
      obtain ⟨hpf, hp2, hsq⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, hsq⟩
    · rintro ⟨hpr, hp2, hsq⟩
      refine Finset.mem_filter.mpr ⟨?_, hp2, hsq⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hpr, (dvd_pow_self p (by norm_num)).trans hsq, hn0⟩
  have h125 : 125 ≤ padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound hn hS h3
  have hev : padicValNat 2 n % 2 = 0 :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3).1
  refine ⟨⟨padicValNat 2 n / 2, by omega⟩, by omega, ?_⟩
  intro p hp _hp2
  have hqdvd : p ^ n.factorization p ∣ n := by
    have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
    rwa [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hn0] at hd
  have h1qdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hlt : p ^ n.factorization p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hne0 : p ^ n.factorization p % 3 ≠ 0 := fun h0 =>
    h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqdvd)
  have hne2 : p ^ n.factorization p % 3 ≠ 2 := by
    intro h2
    have h3dvd : 3 ∣ 1 + p ^ n.factorization p := by
      have hmod : (1 + p ^ n.factorization p) % 3 = 0 := by
        rw [Nat.add_mod, h2]
      exact Nat.dvd_of_mod_eq_zero hmod
    have h3two : 3 ∣ 2 * n := h3dvd.trans h1qdvd
    exact h3 ((by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3two)
  omega

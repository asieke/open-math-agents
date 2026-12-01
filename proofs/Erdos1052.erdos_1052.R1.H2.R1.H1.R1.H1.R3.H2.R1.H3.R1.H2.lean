import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro n hn _ _ _ _ _ _ _ _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have h2pow : 2 ∣ 2 ^ padicValNat 2 n := by
    conv_lhs => rw [← pow_one 2]
    exact pow_dvd_pow 2 ha1
  have hodd : Odd (1 + 2 ^ padicValNat 2 n) :=
    odd_one.add_even (even_iff_two_dvd.mpr h2pow)
  have hnotdvd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  refine ⟨?_, ?_, ?_⟩
  · have hd : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      have h1 : (1 + 2 ^ n.factorization 2) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.dvd_prod_of_mem _ h2mem
      rw [hfac2, hprod] at h1
      exact h1
    have hpowdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hsplit : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpowdvd]
      rw [pow_succ']
      ring
    have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) :=
      hodd.coprime_two_right.pow_right _
    exact hcop.dvd_of_dvd_mul_left (hsplit ▸ hd)
  · have key := congrArg (fun m : ℕ => m.factorization 2) hprod
    have hL : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
        = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    have hR : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply, hfac2,
        Nat.factorization_def 2 Nat.prime_two, padicValNat_self]
    rw [hL, hR] at key
    have hsplit := Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
    rw [← hsplit, hfac2] at key
    have hz : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      exact padicValNat.eq_zero_of_not_dvd hnotdvd
    rw [hz, zero_add] at key
    have hconv : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2
        = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) :=
      Finset.sum_congr rfl (fun p _ => Nat.factorization_def _ Nat.prime_two)
    rw [hconv] at key
    omega
  · intro q hq r hr hr2 hrdvd
    have hqS : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hrn : r ∣ n := by
      have h1 : r ∣ 2 * n := by
        have h2 : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
          hrdvd.trans (Finset.dvd_prod_of_mem _ hqS)
        rwa [hprod] at h2
      rcases hr.dvd_mul.mp h1 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    have hrmem : r ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩
    refine ⟨hrmem, ?_⟩
    intro hrq
    rw [hrq] at hrdvd
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
    have hepos : 0 < n.factorization q :=
      hqprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqS)
    have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q hepos.ne'
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hrdvd
    exact hqprime.not_dvd_one h1

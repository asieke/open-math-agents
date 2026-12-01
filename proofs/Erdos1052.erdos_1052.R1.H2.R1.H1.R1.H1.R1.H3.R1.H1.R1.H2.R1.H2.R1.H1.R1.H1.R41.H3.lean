import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41

/-!
Proof of the largest prime factor statement for unitary perfect numbers.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact hPdvd.mul_left 2
  obtain ⟨r, hr, hrdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hrdiv
    exact hrdiv
  · right
    refine ⟨r, hr, hr2, ?_, hrdiv⟩
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hr).2.2
    have he1 : 1 ≤ n.factorization r :=
      (hrprime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hr)
    by_contra hlt
    have hlt2 : n.factorization r < 2 := Nat.lt_of_not_ge hlt
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hrdiv
    have hrodd : Odd r := Nat.odd_iff.mpr ((hrprime.eq_two_or_odd).resolve_left hr2)
    obtain ⟨k, hrk⟩ := hrodd
    have hrle : r ≤ P := hmax r hr
    have hdiv2 : P ∣ 2 * (k + 1) := by
      have hEq : 1 + r = 2 * (k + 1) := by rw [hrk]; ring
      rwa [hEq] at hrdiv
    rcases (hPprime.dvd_mul).mp hdiv2 with h | h
    · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hr2le : 2 ≤ r := hrprime.two_le
      omega
    · have hle : P ≤ k + 1 := Nat.le_of_dvd (by omega) h
      have hr2le : 2 ≤ r := hrprime.two_le
      omega

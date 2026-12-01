import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41

/-!
The largest prime factor of a unitary perfect number divides one factor
of the unitary product, and a simple odd prime factor cannot supply it.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Dvd.dvd.mul_left hPdvd 2
  obtain ⟨r, hr, hrP⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac] at hrP
    rwa [add_comm] at hrP
  · right
    refine ⟨r, hr, hr2, ?_, hrP⟩
    by_contra hlt
    have hlt2 : n.factorization r < 2 := Nat.lt_of_not_ge hlt
    have hepos : 0 < n.factorization r := by
      rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hr
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one] at hrP
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrge : 3 ≤ r := by
      have h2le := hrprime.two_le
      omega
    have hrleP : r ≤ P := hmax r hr
    have hPge : 3 ≤ P := le_trans hrge hrleP
    have hPne2 : P ≠ 2 := by omega
    have hdiv : P ∣ (r + 1) / 2 := by
      have hreq : 1 + r = 2 * ((r + 1) / 2) := by
        have hodd : r % 2 = 1 := by
          rcases Nat.Prime.eq_two_or_odd hrprime with h | h
          · exact absurd h hr2
          · exact h
        omega
      have hPprod : P ∣ 2 * ((r + 1) / 2) := hreq ▸ hrP
      exact ((Nat.coprime_primes hPprime Nat.prime_two).mpr hPne2).dvd_of_dvd_mul_left hPprod
    have hpos : 0 < (r + 1) / 2 := by omega
    have hle : P ≤ (r + 1) / 2 := Nat.le_of_dvd hpos hdiv
    omega

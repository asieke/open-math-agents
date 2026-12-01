import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H2_R41
import Mathlib

/-! Proof that the largest prime factor divides the 2-part term or a repeated odd prime term. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H2_R41.H3 := by
  intro n P hn hPmem hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hPdvd 2
  have hPprime2 : Prime P := Nat.prime_iff.mp hPprime
  obtain ⟨r, hr, hrdvd⟩ := (Prime.dvd_finsetProd_iff hPprime2 _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfact : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfact] at hrdvd
    rwa [add_comm] at hrdvd
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 1 ≤ n.factorization r := by
      have hne : n.factorization r ≠ 0 := by
        have hsupp : r ∈ n.factorization.support := by
          rw [Nat.support_factorization]
          exact hr
        exact Finsupp.mem_support_iff.mp hsupp
      omega
    have hge : 2 ≤ n.factorization r := by
      by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hrdvd
      have hrle : r ≤ P := hmax r hr
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      obtain ⟨k, hk⟩ := hrodd
      have hfact2 : 1 + r = 2 * (k + 1) := by omega
      rw [hfact2] at hrdvd
      rcases (Nat.Prime.dvd_mul hPprime).mp hrdvd with h2 | hk1
      · have hple : P ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        have hrge : 2 ≤ r := hrprime.two_le
        omega
      · have hkpos : 0 < k + 1 := by omega
        have hple : P ≤ k + 1 := Nat.le_of_dvd hkpos hk1
        have hrge : 2 ≤ r := hrprime.two_le
        omega
    exact ⟨r, hr, hr2, hge, hrdvd⟩

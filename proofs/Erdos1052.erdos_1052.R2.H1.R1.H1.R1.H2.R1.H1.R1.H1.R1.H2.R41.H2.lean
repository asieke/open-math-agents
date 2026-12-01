import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨pos, bal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at bal
  have hdvd : (1 + p) ∣ 2 * n := by
    have h : (1 + p ^ n.factorization p) ∣ 2 * n := bal ▸ Finset.dvd_prod_of_mem _ hp
    rwa [hfac, pow_one] at h
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpodd := hpprime.odd_of_ne_two hp2
  have hp2le := hpprime.two_le
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrprime, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2le := hrprime.two_le
    have hr2 : r ≠ 2 := by
      obtain ⟨b, hb⟩ := hrodd
      omega
    have hrdvd1p : r ∣ 1 + p := by
      simpa [add_comm] using hrdvd
    have hr2n : r ∣ 2 * n := dvd_trans hrdvd1p hdvd
    have hrn : r ∣ n := by
      rcases hrprime.dvd_mul.mp hr2n with h | h
      · exfalso
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
        · omega
        · exact hr2 h1
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrn, pos.ne'⟩
    have hple : p ≤ r := hmin r hrmem hr2
    obtain ⟨k, hk⟩ := hrdvd
    obtain ⟨a, ha⟩ := hpodd
    obtain ⟨b, hb⟩ := hrodd
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hk
      omega
    have hk2 : 2 ≤ k := by omega
    have h2r : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2
    omega

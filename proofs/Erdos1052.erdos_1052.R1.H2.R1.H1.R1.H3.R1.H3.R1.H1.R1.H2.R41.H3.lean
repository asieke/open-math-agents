import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41
import Mathlib.Tactic

/-! Proof of the largest prime factor lemma H3. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hPprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hr, hrdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac] at hrdiv
    have hcomm : (1 + 2 ^ padicValNat 2 n) = 2 ^ padicValNat 2 n + 1 := by ring
    rw [hcomm] at hrdiv
    exact hrdiv
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
    have hn0 : n ≠ 0 := hn.2.ne'
    have hepos : 0 < n.factorization r := hrprime.factorization_pos_of_dvd hn0 hrdvd
    have hrle : r ≤ P := hmax r hr
    have hene1 : n.factorization r ≠ 1 := by
      intro he1
      rw [he1, pow_one] at hrdiv
      obtain ⟨k, hk⟩ : Odd r := hrprime.odd_of_ne_two hr2
      have hr2le : 2 ≤ r := hrprime.two_le
      have hrge : 3 ≤ r := by omega
      have hkpos : 0 < k := by omega
      have hPge : 3 ≤ P := le_trans hrge hrle
      have h1r : 1 + r = 2 * (k + 1) := by omega
      rw [h1r] at hrdiv
      have hPnot2 : ¬ P ∣ 2 := by
        intro h
        have hle2 := Nat.le_of_dvd (by norm_num) h
        omega
      have hPk : P ∣ k + 1 := by
        rcases (hPprime.prime.dvd_mul).mp hrdiv with h | h
        · exact absurd h hPnot2
        · exact h
      have hle : P ≤ k + 1 := Nat.le_of_dvd (by omega) hPk
      omega
    have he2 : 2 ≤ n.factorization r := by omega
    exact ⟨r, hr, hr2, he2, hrdiv⟩

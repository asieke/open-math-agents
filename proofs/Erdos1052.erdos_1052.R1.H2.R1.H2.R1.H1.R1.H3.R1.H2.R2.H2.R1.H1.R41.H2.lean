import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41
import Mathlib

/-! Proof that the smallest odd prime factor of a unitary perfect number, when it occurs
exactly once, plus one is a power of two, by pairing unitary divisors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : 0 < n := hn.2
  have hn0' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn0
  have hpmem := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hpmem.1
  have hpdvd : p ∣ n := hpmem.2.1
  have hppos : 0 < p := hpprime.pos
  have hpsq : ¬ p ^ 2 ∣ n := by
    intro h
    have hle := (hpprime.pow_dvd_iff_le_factorization hn0').mp h
    rw [hfac] at hle
    omega
  obtain ⟨m, hnm⟩ := hpdvd
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hnm
      omega
    · exact h
  have hpnotm : ¬ p ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    apply hpsq
    use k
    rw [hnm, hk]
    ring
  set U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n) with hU
  have hnnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [hU, Finset.sum_insert hnnotmem, hn.1]
    ring
  have memU : ∀ d : ℕ, d ∈ U ↔ d ∣ n ∧ Nat.Coprime d (n / d) := by
    intro d
    constructor
    · intro hd
      rw [hU, Finset.mem_insert] at hd
      rcases hd with rfl | hd
      · refine ⟨dvd_refl _, ?_⟩
        rw [Nat.div_self hn0]
        exact Nat.coprime_one_right _
      · simp [Erdos1052.properUnitaryDivisors] at hd
        exact hd.2
    · rintro ⟨hdvd, hcop⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      have hdle : d ≤ n := Nat.le_of_dvd hn0 hdvd
      rw [hU, Finset.mem_insert]
      rcases eq_or_lt_of_le hdle with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hdpos, h⟩, hdvd, hcop⟩
  have key_mul : ∀ d : ℕ, d ∈ U → ¬ p ∣ d → d * p ∈ U := by
    intro d hdU hpd
    obtain ⟨hdvd, hcop⟩ := (memU d).mp hdU
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
    have hcopdp : Nat.Coprime d p := ((hpprime.coprime_iff_not_dvd).mpr hpd).symm
    have hdvdm : d ∣ m := by
      have h1 : d ∣ p * m := hnm ▸ hdvd
      exact (hcopdp.dvd_mul_left).mp h1
    obtain ⟨t, ht⟩ := hdvdm
    have hdiv : n / d = p * t := by
      rw [hnm, ht, show p * (d * t) = d * (p * t) by ring]
      exact Nat.mul_div_cancel_left (p * t) hdpos
    rw [hdiv] at hcop
    have hcopdt : Nat.Coprime d t := (Nat.coprime_mul_iff_right.mp hcop).2
    have hcopt : Nat.Coprime p t := by
      rw [hpprime.coprime_iff_not_dvd]
      intro hpt
      exact hpnotm (dvd_trans hpt ⟨d, by rw [ht]; ring⟩)
    have hdiv2 : n / (d * p) = t := by
      rw [hnm, ht, show p * (d * t) = (d * p) * t by ring]
      exact Nat.mul_div_cancel_left t (Nat.mul_pos hdpos hppos)
    rw [memU]
    refine ⟨⟨t, by rw [hnm, ht]; ring⟩, ?_⟩
    rw [hdiv2, Nat.coprime_mul_iff_left]
    exact ⟨hcopdt, hcopt⟩
  have key_div : ∀ d : ℕ, d ∈ U → p ∣ d → d / p ∈ U ∧ ¬ p ∣ d / p ∧ (d / p) * p = d := by
    intro d hdU hpd
    obtain ⟨hdvd, hcop⟩ := (memU d).mp hdU
    obtain ⟨e, he⟩ := hpd
    have hdp : d / p = e := by
      rw [he]
      exact Nat.mul_div_cancel_left e hppos
    have hpenot : ¬ p ∣ e := by
      intro hpe
      obtain ⟨k, hk⟩ := hpe
      apply hpsq
      exact dvd_trans ⟨k, by rw [he, hk]; ring⟩ hdvd
    have hepos : 0 < e := by
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      by_contra hcon
      have he0 : e = 0 := Nat.eq_zero_of_not_pos hcon
      rw [he, he0, mul_zero] at hdpos
      exact lt_irrefl 0 hdpos
    have hdvdm : e ∣ m := by
      have h1 : p * e ∣ p * m := by rw [← he, ← hnm]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hppos).mp h1
    obtain ⟨t, ht⟩ := hdvdm
    have hdiv : n / d = t := by
      rw [hnm, he, ht, show p * (e * t) = (p * e) * t by ring]
      exact Nat.mul_div_cancel_left t (Nat.mul_pos hppos hepos)
    rw [hdiv, he] at hcop
    have hcopet : Nat.Coprime e t := (Nat.coprime_mul_iff_left.mp hcop).2
    have hcopep : Nat.Coprime e p := ((hpprime.coprime_iff_not_dvd).mpr hpenot).symm
    have hdiv2 : n / e = p * t := by
      rw [hnm, ht, show p * (e * t) = e * (p * t) by ring]
      exact Nat.mul_div_cancel_left (p * t) hepos
    have heU : e ∈ U := by
      rw [memU]
      refine ⟨⟨p * t, by rw [hnm, ht]; ring⟩, ?_⟩
      rw [hdiv2, Nat.coprime_mul_iff_right]
      exact ⟨hcopep, hcopet⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hdp]; exact heU
    · rw [hdp]; exact hpenot
    · rw [hdp, he]; ring
  have hpart : ∑ d ∈ U, d =
      ∑ d ∈ U.filter (fun d => p ∣ d), d + ∑ d ∈ U.filter (fun d => ¬ p ∣ d), d :=
    (Finset.sum_filter_add_sum_filter_not U (fun d => p ∣ d) (fun d => d)).symm
  have himage : U.filter (fun d => p ∣ d) =
      (U.filter (fun d => ¬ p ∣ d)).image (fun d => d * p) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hdU, hpd⟩
      obtain ⟨h1, h2, h3⟩ := key_div d hdU hpd
      exact ⟨d / p, ⟨h1, h2⟩, h3⟩
    · rintro ⟨e, ⟨heU, hpe⟩, rfl⟩
      exact ⟨key_mul e heU hpe, dvd_mul_left p e⟩
  have hsumB : ∑ d ∈ U.filter (fun d => p ∣ d), d =
      (∑ d ∈ U.filter (fun d => ¬ p ∣ d), d) * p := by
    rw [himage, Finset.sum_image, Finset.sum_mul]
    intro x _ y _ hxy
    exact Nat.mul_right_cancel hppos hxy
  have hdvd2 : p + 1 ∣ 2 * n := by
    use ∑ d ∈ U.filter (fun d => ¬ p ∣ d), d
    rw [← hsumU, hpart, hsumB]
    ring
  rcases (p + 1).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨c, hc⟩ | ⟨r, hrprime, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hrdvd2n : r ∣ 2 * n := dvd_trans hrdvd hdvd2
    have hr2orn : r ∣ 2 ∨ r ∣ n := (Nat.Prime.dvd_mul hrprime).mp hrdvd2n
    have hrdvdn : r ∣ n := by
      rcases hr2orn with h | h
      · exfalso
        have hrle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
        have hrge : 2 ≤ r := hrprime.two_le
        obtain ⟨a, ha⟩ := hrodd
        omega
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrdvdn, hn0'⟩
    have hrne2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨a, ha⟩ := hrodd
      omega
    have hple : p ≤ r := hmin r hrmem hrne2
    have hrle : r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hrdvd
    have hpodd : Odd p := by
      rcases hpprime.eq_two_or_odd' with h | h
      · exact absurd h hp2
      · exact h
    have hrcases : r = p ∨ r = p + 1 := by omega
    rcases hrcases with hrp | hrp
    · have h1 : p ∣ p + 1 := hrp ▸ hrdvd
      have hiff : p ∣ 1 ↔ p ∣ p + 1 := Nat.dvd_add_iff_right (dvd_refl p)
      have h2 : p ∣ 1 := hiff.mpr h1
      have h3 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h2
      have h4 : 2 ≤ p := hpprime.two_le
      omega
    · obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hrodd
      omega

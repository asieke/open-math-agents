import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41

lemma add_one_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors) (hfac : n.factorization p = 1) :
    p + 1 ∣ 2 * n := by
  obtain ⟨hsum, hn_pos⟩ := hn
  have hn0 : n ≠ 0 := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_pos : 0 < p := hp.pos
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  set m := n / p with hm_def
  have hnm : n = p * m := (Nat.mul_div_cancel' hp_dvd).symm
  have hpm : ¬ p ∣ m := by
    intro h
    have hsq : p ^ 2 ∣ n := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rw [hnm, hk]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hsq
    omega
  set U : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d)) with hU_def
  have memU : ∀ d : ℕ, d ∈ U ↔ d ∣ n ∧ Nat.Coprime d (n / d) := by
    intro d
    simp only [hU_def, Finset.mem_filter, Nat.mem_divisors]
    tauto
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    rw [memU]
    simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hdvd, hcop⟩
      by_cases hd : d = n
      · exact Or.inl hd
      · refine Or.inr ⟨⟨?_, ?_⟩, hdvd, hcop⟩
        · have hd0 : d ≠ 0 := by
            rintro rfl
            simp at hdvd
            omega
          omega
        · exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd) hd
    · rintro (hd | ⟨-, hdvd, hcop⟩)
      · rw [hd]
        refine ⟨dvd_refl n, ?_⟩
        rw [Nat.div_self hn_pos]
        exact Nat.coprime_one_right n
      · exact ⟨hdvd, hcop⟩
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have sumU : ∑ d ∈ U, d = 2 * n := by
    rw [hU_eq, Finset.sum_insert hn_not_mem, hsum]
    ring
  set A : Finset ℕ := U.filter (fun d => ¬ p ∣ d) with hA_def
  set B : Finset ℕ := U.filter (fun d => p ∣ d) with hB_def
  have hB_eq : B = A.image (fun d => p * d) := by
    ext x
    simp only [hB_def, hA_def, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hxU, hpx⟩
      rw [memU] at hxU
      obtain ⟨hxdvd, hxcop⟩ := hxU
      refine ⟨x / p, ⟨?_, ?_⟩, Nat.mul_div_cancel' hpx⟩
      · rw [memU]
        have hd_m : x / p ∣ m := by
          have h1 : p * (x / p) ∣ p * m := by
            rw [Nat.mul_div_cancel' hpx, ← hnm]
            exact hxdvd
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1
        have hnot : ¬ p ∣ x / p := fun h => hpm (dvd_trans h hd_m)
        have hdx : x / p ∣ x := ⟨p, by rw [mul_comm]; exact (Nat.mul_div_cancel' hpx).symm⟩
        refine ⟨dvd_trans hdx hxdvd, ?_⟩
        have h_nd : n / (x / p) = p * (m / (x / p)) := by
          rw [hnm]
          exact Nat.mul_div_assoc p hd_m
        have h_nx : n / x = m / (x / p) := by
          conv_lhs => rw [hnm, ← Nat.mul_div_cancel' hpx]
          exact Nat.mul_div_mul_left m (x / p) hp_pos
        rw [h_nd]
        rw [h_nx] at hxcop
        have hcop1 : Nat.Coprime (x / p) (m / (x / p)) :=
          hxcop.coprime_dvd_left hdx
        have hcop2 : Nat.Coprime (x / p) p :=
          (hp.coprime_iff_not_dvd.mpr hnot).symm
        exact hcop2.mul_right hcop1
      · intro h
        have hd_m : x / p ∣ m := by
          have h1 : p * (x / p) ∣ p * m := by
            rw [Nat.mul_div_cancel' hpx, ← hnm]
            exact hxdvd
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1
        exact hpm (dvd_trans h hd_m)
    · rintro ⟨d, ⟨hdU, hdnot⟩, rfl⟩
      rw [memU] at hdU
      obtain ⟨hddvd, hdcop⟩ := hdU
      have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hdnot).symm
      have hd_m : d ∣ m := by
        apply hcop_dp.dvd_of_dvd_mul_left
        rw [← hnm]
        exact hddvd
      refine ⟨?_, dvd_mul_right p d⟩
      rw [memU]
      have h_nd : n / d = p * (m / d) := by
        rw [hnm]
        exact Nat.mul_div_assoc p hd_m
      have h_npd : n / (p * d) = m / d := by
        conv_lhs => rw [hnm]
        exact Nat.mul_div_mul_left m d hp_pos
      refine ⟨by rw [hnm]; exact Nat.mul_dvd_mul_left p hd_m, ?_⟩
      rw [h_npd]
      rw [h_nd] at hdcop
      have hcop1 : Nat.Coprime d (m / d) :=
        hdcop.coprime_dvd_right (dvd_mul_left (m / d) p)
      have hcop2 : Nat.Coprime p (m / d) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro h
        exact hpm (dvd_trans h (Nat.div_dvd_of_dvd hd_m))
      exact hcop2.mul_left hcop1
  have sumB : ∑ d ∈ B, d = p * ∑ d ∈ A, d := by
    rw [hB_eq, Finset.sum_image]
    · rw [Finset.mul_sum]
    · intro a _ b _ h
      exact Nat.mul_left_cancel hp_pos h
  have sum_split : (∑ d ∈ B, d) + ∑ d ∈ A, d = 2 * n := by
    have h := Finset.sum_filter_add_sum_filter_not U (fun d => p ∣ d) (fun d => d)
    rw [sumU] at h
    exact h
  refine ⟨∑ d ∈ A, d, ?_⟩
  rw [sumB] at sum_split
  have : (p + 1) * ∑ d ∈ A, d = p * ∑ d ∈ A, d + ∑ d ∈ A, d := by ring
  rw [this]
  exact sum_split.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41.H2 := by
  intro n p hn hp_mem hp2 hmin hfac
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p + 1 ∣ 2 * n := add_one_dvd_two_mul hn hp_mem hfac
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hrodd
    have hr_dvd_two_n : r ∣ 2 * n := dvd_trans hrdvd hdvd
    have hr_dvd_n : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hrp).mp hr_dvd_two_n with h | h
      · exfalso
        have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
        have hge : 2 ≤ r := hrp.two_le
        exact hr2 (by omega)
      · exact h
    have hr_mem : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrp, hr_dvd_n, hn0⟩
    have hple : p ≤ r := hmin r hr_mem hr2
    obtain ⟨k, hk⟩ := hrdvd
    have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    have hk2 : 2 ≤ k := by
      by_contra h
      have hlt : k < 2 := by omega
      interval_cases k
      · simp at hk
      · rw [mul_one] at hk
        obtain ⟨a, ha⟩ := hpodd
        obtain ⟨b, hb⟩ := hrodd
        omega
    have h2r : 2 * r ≤ p + 1 := by
      rw [hk, mul_comm 2 r]
      exact Nat.mul_le_mul_left r hk2
    have hrge : 2 ≤ r := hrp.two_le
    omega

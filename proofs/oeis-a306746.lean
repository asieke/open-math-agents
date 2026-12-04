import OMAStatements.S_oeis_a306746

theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  intro m h
  obtain ⟨⟨P, hP, hcard⟩, _⟩ := h
  obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : ℕ, p < q ∧ P = {p, q} := by
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact ⟨a, b, hab, hpair⟩
    · exact ⟨b, a, hba, hpair.trans (Finset.pair_comm a b)⟩
  obtain ⟨hprimes, hclosed, hnonempty, hmUpper, hmLower⟩ := hP
  rw [Finset.max'_pair, max_eq_right hpq.le] at hmUpper hmLower
  have hpMem : p ∈ ({p, q} : Finset ℕ) := Finset.mem_insert_self _ _
  obtain ⟨hpPrime, hpNotDvd⟩ := hprimes p hpMem
  have hpNeTwo : p ≠ 2 := by
    rintro rfl
    exact hpNotDvd (dvd_mul_right 2 m)
  have hpTwo := hpPrime.two_le
  have hqFour : 4 ≤ q := by omega
  let n := 2 * m - p
  have hqn : q < n := by
    dsimp [n]
    omega
  have hnFour : n < 4 * q := by
    dsimp [n]
    omega
  have hnsq : n < q ^ 2 := by
    rw [pow_two]
    exact hnFour.trans_le (Nat.mul_le_mul_right q hqFour)
  have hnOne : 1 < n := by omega
  have hpNotDvdN : ¬ p ∣ n := by
    intro hd
    apply hpNotDvd
    simpa only [n, Nat.sub_add_cancel (show p ≤ 2 * m by omega)] using
      dvd_add hd (dvd_refl p)
  have hprod : (∏ r ∈ ({p, q} : Finset ℕ), (2 * m - r)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hrq : r ≤ q := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hpq.le
      · exact (Finset.mem_singleton.mp hr).le
    omega
  have hnDvd : n ∣ ∏ r ∈ ({p, q} : Finset ℕ), (2 * m - r) :=
    Finset.dvd_prod_of_mem (fun r => 2 * m - r) hpMem
  have hnFactors : n.primeFactors = {q} := by
    apply (Nat.nonempty_primeFactors.mpr hnOne).subset_singleton_iff.mp
    intro r hr
    obtain ⟨hrPrime, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrPair := hclosed (Nat.mem_primeFactors.mpr ⟨hrPrime, hrDvd.trans hnDvd, hprod⟩)
    rcases Finset.mem_insert.mp hrPair with rfl | hrq
    · exact (hpNotDvdN hrDvd).elim
    · exact hrq
  obtain ⟨k, hpow⟩ : ∃ k : ℕ, n = q ^ k := by
    refine ⟨n.factorization q, ?_⟩
    simpa only [hnFactors, Finset.prod_singleton] using
      Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  by_cases hk : 2 ≤ k
  · have hle : q ^ 2 ≤ q ^ k := pow_le_pow_right₀ (by omega) hk
    omega
  · interval_cases k <;> simp only [pow_zero, pow_one] at hpow <;> omega

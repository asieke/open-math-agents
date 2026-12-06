import OMAStatements.S_arxiv_1907_10868

namespace OMA1907

lemma exists_bad_prime (n : ℕ) (hn : n % 4 = 3) :
    ∃ p ∈ n.primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p n) := by
  by_contra h
  push Not at h
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> [left; right] <;> ring_nf <;> omega
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> [left; right] <;> ring_nf <;> omega
  omega

lemma not_norm (n c : ℕ) (hn : n % 4 = 3) (hc : c ≠ 0) (hco : Nat.Coprime n c) :
    ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = (n : ℚ) / (c : ℚ) := by
  rintro ⟨x, y, -, hxy⟩
  obtain ⟨p, hp, hp4, hodd⟩ := exists_bad_prime n hn
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by omega
  have hpc : ¬ p ∣ c := fun h => by
    have h1 := Nat.dvd_gcd hpn h
    rw [Nat.Coprime.gcd_eq_one hco] at h1
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one h1)
  set D : ℕ := x.den * y.den with hD
  have hD0 : D ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  set a : ℤ := x.num * y.den
  set b : ℤ := y.num * x.den
  have hxa : x = a / D := by
    simp only [a, hD]; push_cast
    rw [mul_div_mul_right _ _ (by exact_mod_cast y.den_nz)]; exact (Rat.num_div_den x).symm
  have hyb : y = b / D := by
    simp only [b, hD]; push_cast
    rw [mul_comm (x.den : ℚ), mul_div_mul_right _ _ (by exact_mod_cast x.den_nz)]
    exact (Rat.num_div_den y).symm
  have key : ((c * a.natAbs : ℕ) : ℤ) ^ 2 + ((c * b.natAbs : ℕ) : ℤ) ^ 2 = ((n * c * D ^ 2 : ℕ) : ℤ) := by
    have h2 : ((c : ℚ) * a) ^ 2 + ((c : ℚ) * b) ^ 2 = (n * c * D ^ 2 : ℚ) := by
      rw [hxa, hyb] at hxy
      have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
      have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
      field_simp at hxy
      linear_combination (c : ℚ) * hxy
    push_cast
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ← mul_pow, ← mul_pow]
    exact_mod_cast h2
  have keyN : n * c * D ^ 2 = (c * a.natAbs) ^ 2 + (c * b.natAbs) ^ 2 := by
    exact_mod_cast key.symm
  have hN0 : n * c * D ^ 2 ≠ 0 := by positivity
  have hev := Nat.eq_sq_add_sq_iff.mp ⟨_, _, keyN⟩ p
    (Nat.mem_primeFactors.mpr ⟨hpp, (hpn.mul_right c).mul_right _, hN0⟩) hp4
  have := Fact.mk hpp
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul hn0 hc,
    padicValNat.pow D 2, padicValNat.eq_zero_of_not_dvd hpc] at hev
  apply hodd
  have : Even (2 * padicValNat p D) := even_two_mul _
  simpa [Nat.even_add, this] using hev

lemma m_odd (j : ℕ) : Odd (OMA.S_arxiv_1907_10868.m j) := by
  cases j with
  | zero => simp [OMA.S_arxiv_1907_10868.m]
  | succ j =>
    simp only [OMA.S_arxiv_1907_10868.m]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun _ _ => odd_two_mul_add_one _)

lemma n_mod (j : ℕ) : (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨s, hs⟩ := (m_odd j).pow (n := 4)
  omega

lemma n_dvd_m (j k : ℕ) (h : j < k) :
    (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1) ∣ OMA.S_arxiv_1907_10868.m k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [OMA.S_arxiv_1907_10868.m]
  exact Finset.dvd_prod_of_mem (fun l : Fin (k + 1) => 2 * OMA.S_arxiv_1907_10868.m l ^ 4 + 1)
    (Finset.mem_univ (⟨j, h⟩ : Fin (k + 1)))

lemma n_coprime (j k : ℕ) (h : j < k) :
    Nat.Coprime (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1) (2 * OMA.S_arxiv_1907_10868.m k ^ 4 + 1) := by
  obtain ⟨t, ht⟩ := n_dvd_m j k h
  rw [ht]
  set N := 2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1
  have : 2 * (N * t) ^ 4 + 1 = 1 + (2 * N ^ 3 * t ^ 4) * N := by ring
  rw [this, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

end OMA1907

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · have := OMA1907.not_norm _ 1 (OMA1907.n_mod j) one_ne_zero (Nat.coprime_one_right _)
    simpa using this
  · refine OMA1907.not_norm _ _ (OMA1907.n_mod j) (by omega) ?_
    rcases lt_or_gt_of_ne hjk with h | h
    · exact OMA1907.n_coprime j k h
    · exact (OMA1907.n_coprime k j h).symm

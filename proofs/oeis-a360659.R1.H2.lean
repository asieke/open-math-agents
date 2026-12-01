import OMAReductions.R_oeis_a360659_R1

open OMA.S_oeis_a360659

namespace LiouvilleFlip

def flipSign (p q : ℕ) : ℤ := if q = p then 1 else -1

abbrev minusSign : ℕ → ℤ := fun _ => -1

lemma val_mul (s : ℕ → ℤ) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    val s (k * m) = val s k * val s m := by
  change (k * m).factorization.prod (fun q e => s q ^ e) = _ * _
  rw [Nat.factorization_mul hk hm, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
  rfl

lemma val_prime (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : val s p = s p := by
  simp [val, hp.primeFactors, hp.factorization_self]

lemma val_flip_eq {p k : ℕ} (h : ¬p ∣ k) : val (flipSign p) k = val minusSign k := by
  apply Finset.prod_congr rfl
  intro q hq
  have hne : q ≠ p := by rintro rfl; exact h (Nat.dvd_of_mem_primeFactors hq)
  simp [flipSign, hne, minusSign]

lemma S_succ (s : ℕ → ℤ) (n : ℕ) : S s (n + 1) = S s n + val s (n + 1) := by
  exact Finset.sum_Icc_succ_top (by omega) _

lemma flip_sum {p : ℕ} (hp : p.Prime) (n : ℕ) (h : n < p * p) :
    S (flipSign p) n = S minusSign n + 2 * S minusSign (n / p) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, S_succ minusSign n, ih (by omega)]
    by_cases hd : p ∣ n + 1
    · have hd' := hd
      obtain ⟨m, he⟩ := hd'
      have hm : m ≠ 0 := by rintro rfl; simp at he
      have hmp : m < p := by
        apply (Nat.mul_lt_mul_left hp.pos).mp
        omega
      have hnd : ¬p ∣ m := fun H => (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) H).not_gt hmp
      have hdiv : n / p + 1 = m := by
        simpa [he, hp.pos] using (Nat.succ_div_of_dvd hd).symm
      rw [Nat.succ_div_of_dvd hd, S_succ, hdiv, he, val_mul _ hp.ne_zero hm,
        val_mul _ hp.ne_zero hm, val_prime _ hp, val_prime _ hp, val_flip_eq hnd]
      simp [flipSign, minusSign]
      ring
    · rw [Nat.succ_div_of_not_dvd hd, val_flip_eq hd]
      ring

lemma lower_bound (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (n : ℕ) :
    -(n : ℤ) ≤ S s n := by
  have hv (k : ℕ) : |val s k| = 1 := by
    rw [val, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro p hp
    rcases hs p (Nat.prime_of_mem_primeFactors hp) with h | h <;> simp [abs_pow, h]
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, Nat.cast_succ]
    have hk := neg_abs_le (val s (n + 1))
    rw [hv] at hk
    omega

lemma minimum_le (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (n : ℕ) :
    a n ≤ S s n := by
  apply csInf_le
  · refine ⟨-(n : ℤ), ?_⟩
    rintro v ⟨t, ht, rfl⟩
    exact lower_bound t ht n
  · exact ⟨s, hs, rfl⟩

lemma min_le_flip (p n : ℕ) : a n ≤ S (flipSign p) n := by
  apply minimum_le
  intro q _
  by_cases h : q = p <;> simp [flipSign, h]

lemma good_flip {n p : ℕ} (hp : p.Prime) (h : n < p * p) (hneg : S minusSign (n / p) < 0) :
    a n < S minusSign n := by
  have H := min_le_flip p n
  rw [flip_sum hp n h] at H
  omega

abbrev window (k : ℕ) : Prop :=
  k = 3 ∨ k = 5 ∨ 7 ≤ k ∧ k ≤ 9 ∨ 11 ≤ k ∧ k ≤ 15 ∨
    17 ≤ k ∧ k ≤ 25 ∨ 41 ≤ k ∧ k ≤ 82

set_option maxRecDepth 10000 in
lemma window_neg {k : ℕ} (h : window k) : S minusSign k < 0 := by
  have cert : ∀ i : Fin 83, window i.val → S minusSign i.val < 0 := by decide +kernel
  exact cert ⟨k, by unfold window at h; omega⟩ h

lemma use_window {n : ℕ} (p : ℕ) (hp : p.Prime) (hn : n < p * p) (hw : window (n / p)) :
    a n < S minusSign n := good_flip hp hn (window_neg hw)

lemma large {n : ℕ} (hn : 6900 ≤ n) : a n < S minusSign n := by
  obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 82) (by omega)
  have hnp : n < 82 * p := by omega
  have h82 : 82 ≤ p := by omega
  apply use_window p hp (lt_of_lt_of_le hnp (Nat.mul_le_mul_right p h82))
  have hl : 41 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
  have hu : n / p < 82 := (Nat.div_lt_iff_lt_mul hp.pos).2 hnp
  unfold window
  omega

set_option maxRecDepth 10000 in
lemma two_flip {n : ℕ} (hl : 28 ≤ n) (hu : n < 33) : a n < S minusSign n := by
  apply lt_of_le_of_lt (min_le_flip 2 n)
  interval_cases n <;> decide +kernel

lemma small {n : ℕ} (hl : 20 < n) (hu : n < 6900) : a n < S minusSign n := by
  by_cases h28 : n < 28
  · exact use_window 7 (by decide) (by omega) (by unfold window; omega)
  by_cases h33 : n < 33
  · exact two_flip (by omega) (by omega)
  by_cases h44 : n < 44
  · exact use_window 11 (by decide) (by omega) (by unfold window; omega)
  by_cases h52 : n < 52
  · exact use_window 13 (by decide) (by omega) (by unfold window; omega)
  by_cases h68 : n < 68
  · exact use_window 17 (by decide) (by omega) (by unfold window; omega)
  by_cases h78 : n < 78
  · exact use_window 13 (by decide) (by omega) (by unfold window; omega)
  by_cases h110 : n < 110
  · exact use_window 11 (by decide) (by omega) (by unfold window; omega)
  by_cases h130 : n < 130
  · exact use_window 13 (by decide) (by omega) (by unfold window; omega)
  by_cases h172 : n < 172
  · exact use_window 43 (by decide) (by omega) (by unfold window; omega)
  by_cases h230 : n < 230
  · exact use_window 23 (by decide) (by omega) (by unfold window; omega)
  by_cases h310 : n < 310
  · exact use_window 31 (by decide) (by omega) (by unfold window; omega)
  by_cases h430 : n < 430
  · exact use_window 43 (by decide) (by omega) (by unfold window; omega)
  by_cases h610 : n < 610
  · exact use_window 61 (by decide) (by omega) (by unfold window; omega)
  by_cases h848 : n < 848
  · exact use_window 53 (by decide) (by omega) (by unfold window; omega)
  by_cases h1222 : n < 1222
  · exact use_window 47 (by decide) (by omega) (by unfold window; omega)
  by_cases h1846 : n < 1846
  · exact use_window 71 (by decide) (by omega) (by unfold window; omega)
  by_cases h2782 : n < 2782
  · exact use_window 107 (by decide) (by omega) (by unfold window; omega)
  by_cases h4489 : n < 4489
  · exact use_window 67 (by decide) (by omega) (by unfold window; omega)
  exact use_window 89 (by decide) (by omega) (by unfold window; omega)

end LiouvilleFlip

theorem OMA.solution : OMA.R_oeis_a360659_R1.H2 := by
  intro n hn
  by_cases h : n < 6900
  · exact LiouvilleFlip.small hn h
  · exact LiouvilleFlip.large (by omega)

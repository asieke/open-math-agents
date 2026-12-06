import OMAStatements.S_arxiv_2501_00716
import Mathlib

namespace OMA.Aux250100716

open Polynomial OMA.S_arxiv_2501_00716

lemma hxi_zero : hxi 0 = X - 1 := by
  rw [hxi]

lemma hxi_succ (n : ℕ) : hxi (n + 1) = X ^ 2 * (X - 1) * derivative (hxi n) := by
  rw [hxi]

-- Coefficient recursion: c^{n+1}_{j+2} = j c^n_j - (j+1) c^n_{j+1}.
lemma coeff_succ (n j : ℕ) :
    (hxi (n + 1)).coeff (j + 2) =
      (j : ℤ) * (hxi n).coeff j - ((j : ℤ) + 1) * (hxi n).coeff (j + 1) := by
  rw [hxi_succ, mul_assoc, coeff_X_pow_mul, sub_mul, coeff_sub, one_mul, coeff_derivative]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_low (n j : ℕ) (hj : j < 2) : (hxi (n + 1)).coeff j = 0 := by
  rw [hxi_succ, mul_assoc, coeff_X_pow_mul']
  rw [if_neg (by omega)]

lemma coeff_high : ∀ n j : ℕ, 2 * n + 1 < j → (hxi n).coeff j = 0
  | 0, j, hj => by
    rw [hxi_zero, coeff_sub, coeff_X, coeff_one, if_neg (by omega), if_neg (by omega)]
    simp
  | n + 1, j, hj => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [coeff_succ, coeff_high n i (by omega), coeff_high n (i + 1) (by omega)]
    simp

lemma df (n : ℕ) :
    (2 * (n + 1) - 1).doubleFactorial = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
  cases n with
  | zero => simp
  | succ n =>
    have h1 : 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 := by omega
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    ring

lemma df' (n : ℕ) :
    (2 * (n + 1) + 1).doubleFactorial = (2 * n + 3) * (2 * n + 1).doubleFactorial := by
  have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [h1, Nat.doubleFactorial_add_two]

lemma lead : ∀ n : ℕ, (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ)
  | 0 => by
    rw [hxi_zero, coeff_sub, coeff_X, coeff_one]
    simp
  | n + 1 => by
    have h : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h, coeff_succ, lead n, coeff_high n (2 * n + 1 + 1) (by omega), df]
    push_cast
    ring

lemma low : ∀ n : ℕ, (hxi (n + 1)).coeff (n + 2) = (-1) ^ (n + 1) * ((n + 1).factorial : ℤ) ∧
    ∀ k ≤ n + 1, (hxi (n + 1)).coeff k = 0
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [coeff_succ, hxi_zero, coeff_sub, coeff_X, coeff_one, coeff_sub, coeff_X, coeff_one]
      simp
    · intro k hk
      exact coeff_low 0 k (by omega)
  | n + 1 => by
    obtain ⟨h1, h2⟩ := low n
    refine ⟨?_, ?_⟩
    · rw [coeff_succ, h1, h2 (n + 1) le_rfl, Nat.factorial_succ (n + 1)]
      push_cast
      ring
    · intro k hk
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · exact coeff_low _ k hk2
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
        rw [coeff_succ, h2 i (by omega), h2 (i + 1) (by omega)]
        simp

lemma second : ∀ n : ℕ,
    3 * (hxi (n + 1)).coeff (2 * (n + 1)) = -((2 * (n + 1) + 1).doubleFactorial : ℤ)
  | 0 => by
    have h : 2 * (0 + 1) = 0 + 2 := by omega
    rw [h, coeff_succ, hxi_zero, coeff_sub, coeff_X, coeff_one, coeff_sub, coeff_X, coeff_one]
    simp [Nat.doubleFactorial]
  | n + 1 => by
    have h : 2 * (n + 1 + 1) = 2 * (n + 1) + 2 := by omega
    have e := second n
    have l := lead (n + 1)
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h3 : 2 * (n + 1) + 2 + 1 = (2 * (n + 1) + 1) + 2 := by omega
    rw [h2] at l
    rw [df' n] at e
    rw [h, coeff_succ, l, h3, Nat.doubleFactorial_add_two, df' n]
    push_cast at e ⊢
    linear_combination (2 * (n : ℤ) + 2) * e

end OMA.Aux250100716

open Polynomial OMA.S_arxiv_2501_00716 OMA.Aux250100716

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := lead (m + 1)
  obtain ⟨h1, h2⟩ := low m
  refine ⟨?_, hl, second m, h1, h2, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact coeff_high _ N hN
    · rw [hl]
      exact_mod_cast Nat.doubleFactorial_pos _ |>.ne'
  · intro h2n
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have e : p + 1 + 1 - 1 = p + 1 := by omega
    rw [e]
    have e2 : p + 1 + 1 + 2 = (p + 2) + 2 := by omega
    rw [e2, coeff_succ, (low p).1, Nat.factorial_succ (p + 1)]
    push_cast
    ring

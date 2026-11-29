import OMAReductions.R_oeis_a334168_R1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace FiniteLogGap

set_option maxHeartbeats 3000000 in
lemma logError :
    |18469815055 * Real.log 10 - 42528320816| < 1 / 2000000000 := by
  have h₂ := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) 25
  have h₅ := Real.sum_range_sub_log_div_le (x := 1/9) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at h₂ h₅
  have split : Real.log 10 = 3 * Real.log 2 + Real.log (5/4) := by
    rw [show (10:ℝ) = 2^3*(5/4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [abs_le] at h₂ h₅
  rw [split, abs_lt]
  constructor <;> linarith only [h₂.1, h₂.2, h₅.1, h₅.2]

lemma integerGap (n : ℕ) (hn : 2 ≤ n) (hu : n < 10^9) (j : ℤ) :
    1 ≤ |42528320816 * (n:ℝ) - 18469815055 * (j:ℝ)| := by
  have hp : 0 < (n:ℤ) := by omega
  have hu' : (n:ℤ) < 1000000000 := by exact_mod_cast hu
  have ne : 42528320816 * (n:ℤ) - 18469815055*j ≠ 0 := by
    intro hz
    -- The Bézout identity forces the denominator to divide n.
    have dvd : (18469815055:ℤ) ∣ (n:ℤ) := by
      refine ⟨17694891946*j - 40743994417*n, ?_⟩
      linear_combination 17694891946 * hz
    exact (not_le_of_gt (hu'.trans (by norm_num : (1000000000:ℤ) < 18469815055)))
      (Int.le_of_dvd hp dvd)
  have h : (1:ℤ) ≤ |42528320816 * (n:ℤ) - 18469815055*j| := by
    exact Int.add_one_le_iff.mpr (abs_pos.mpr ne)
  exact_mod_cast h

lemma rationalGap (n : ℕ) (hn : 2 ≤ n) (hu : n < 10^9) (j : ℤ) :
    1 / 36939630110 < |(n:ℝ) * Real.log 10 - (j:ℝ)| := by
  have hu' : (n:ℝ) < 1000000000 := by exact_mod_cast hu
  have err : |(n:ℝ) * (18469815055 * Real.log 10 - 42528320816)| < 1/2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ (n:ℝ) * (1 / 2000000000) :=
        mul_le_mul_of_nonneg_left logError.le (Nat.cast_nonneg n)
      _ < _ := by linarith
  have tri := abs_add_le (18469815055 * ((n:ℝ)*Real.log 10-j))
    (-((n:ℝ) * (18469815055 * Real.log 10 - 42528320816)))
  rw [show 18469815055 * ((n:ℝ)*Real.log 10-j) +
      -((n:ℝ) * (18469815055 * Real.log 10 - 42528320816)) =
      42528320816*(n:ℝ) - 18469815055*j by ring,
    abs_neg, abs_mul (18469815055:ℝ), abs_of_pos (by norm_num : (0:ℝ)<18469815055)] at tri
  linarith only [integerGap n hn hu j, err, tri]

lemma largeMargin (n : ℕ) (hn : 14 ≤ n) :
    9*(n:ℝ)^2/(10:ℝ)^n < 1 / 36939630110 := by
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  rw [one_mul]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ (10:ℝ)]
    have hn' : (14:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-1)]

lemma smallMargin (n : ℕ) (hn : 2 ≤ n) (hu : n < 14) (j : ℤ) :
    9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10 - j| := by
  let k : ℤ := (2302*n/1000 : ℕ)
  have h := abs_lt.mp logError
  have lo : 2302/1000 < Real.log 10 := by linarith only [h.1]
  have hi : Real.log 10 < 2303/1000 := by linarith only [h.2]
  have bounds :
      (k:ℝ) + 9*(n:ℝ)^2/10^n < (n:ℝ)*(2302/1000) ∧
      (n:ℝ)*(2303/1000) + 9*(n:ℝ)^2/10^n < (k:ℝ)+1 := by
    dsimp [k]
    interval_cases n <;> norm_num
  rcases le_or_gt j k with hj | hj
  · have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [hj', bounds.1, mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg n)]
  · have hj' : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [hj', bounds.2, mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg n)]

end FiniteLogGap

theorem OMA.solution : OMA.R_oeis_a334168_R1.H2 := by
  intro n hn hu j
  by_cases h : n < 14
  · exact FiniteLogGap.smallMargin n hn h j
  · exact (FiniteLogGap.largeMargin n (by omega)).trans (FiniteLogGap.rationalGap n hn hu j)

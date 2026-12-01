import OMAReductions.R_oeis_a000009_R8_H2_R1_H2_R1

namespace PartitionTruncation

open OMA.S_oeis_a000009
open PowerSeries PowerSeries.WithPiTopology

lemma partition_inverse :
    pentagonalSeries ℤ * mk (fun n => (partitionCount n : ℤ)) = 1 := by
  have hP : HasProd (fun i : ℕ => ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j))
      (mk fun n => (partitionCount n : ℤ)) := by
    simpa [Nat.Partition.restricted, partitionCount] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have h := hP.mul (hasProd_one_sub_X_pow ℤ)
  have hfac (i : ℕ) : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simp only [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  simp only [hfac] at h
  rw [mul_comm]
  exact h.unique hasProd_one

/-- The imported partition convolution gives the factorization at the doubled variable. -/
lemma partition_expand :
    mk (fun n => (partitionCount n : ℤ)) =
      expand 2 (by decide) (mk fun n => (partitionCount n : ℤ)) *
        mk (fun n => (strictPartitionCount n : ℤ)) := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    OMA.R_oeis_a000009_R8_H2_R1.partitionCount_eq_conv n]
  push_cast
  apply Finset.sum_of_injOn (fun m => 2 * m)
  · intro a _ b _ h
    dsimp at h
    omega
  · intro a ha
    simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢
    omega
  · intro k hk h
    simp only [coeff_expand, coeff_mk]
    rw [if_neg, zero_mul]
    rintro ⟨a, rfl⟩
    apply h
    exact ⟨a, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
  · intro m hm
    simp only [coeff_expand_mul, coeff_mk]
    ring

lemma strict_series :
    mk (fun n => (strictPartitionCount n : ℤ)) =
      expand 2 (by decide) (pentagonalSeries ℤ) * mk (fun n => (partitionCount n : ℤ)) := by
  conv_rhs => rw [partition_expand]
  rw [← mul_assoc, ← map_mul, partition_inverse, map_one, one_mul]

lemma index_interval {n : ℕ} {j : ℤ} (h : 2 * pentagonal j ≤ n) :
    j ∈ Finset.Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ) := by
  have hi : 2 * (pentagonal j : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
  rw [two_mul_natCast_pentagonal] at hi
  have hj : j ^ 2 ≤ (n : ℤ) := by
    rcases le_or_gt j 0 with hj | hj
    · nlinarith [sq_nonneg j]
    · nlinarith [mul_nonneg (show 0 ≤ j - 1 by omega) hj.le]
  have ha : j.natAbs ^ 2 ≤ n := by
    exact_mod_cast (show (j.natAbs : ℤ) ^ 2 ≤ (n : ℤ) by rwa [Int.natCast_natAbs, sq_abs])
  have hs := Nat.le_sqrt'.mpr ha
  have hs' : |j| ≤ (n.sqrt : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs
  exact Finset.mem_Icc.mpr (abs_le.mp hs')

def term (n : ℕ) (j : ℤ) : ℤ :=
  if 2 * pentagonal j ≤ n then
    (j.negOnePow : ℤ) * (partitionCount (n - 2 * pentagonal j) : ℤ)
  else 0

/-- Only doubled pentagonal exponents contribute to the coefficient at degree n. -/
lemma full_sum (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ), term n j) = (strictPartitionCount n : ℤ) := by
  classical
  have hc := congrArg (coeff n) strict_series
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc]
  unfold term
  rw [← Finset.sum_filter]
  apply Finset.sum_of_injOn (fun j : ℤ => 2 * pentagonal j)
  · intro a _ b _ hab
    apply pentagonal_injective
    dsimp at hab
    omega
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro k hk hmiss
    by_cases hd : 2 ∣ k
    · obtain ⟨a, rfl⟩ := hd
      have ha : a ∉ Set.range pentagonal := by
        rintro ⟨j, rfl⟩
        apply hmiss
        have hj : 2 * pentagonal j ≤ n := by have := Finset.mem_range.mp hk; omega
        exact ⟨j, Finset.mem_filter.mpr ⟨index_interval hj, hj⟩, rfl⟩
      simp [coeff_pentagonalSeries_eq_zero ℤ ha]
    · simp [coeff_expand_of_not_dvd 2 (by decide) _ hd]
  · intro j hj
    simp only [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, coeff_mk]
    rfl

lemma partition_monotone : Monotone partitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  let addOne (P : Nat.Partition n) : Nat.Partition (n + 1) :=
    { parts := 1 ::ₘ P.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · decide
        · exact P.parts_pos hi
      parts_sum := by rw [Multiset.sum_cons, P.parts_sum, add_comm] }
  apply Fintype.card_le_of_injective addOne
  intro P Q he
  apply Nat.Partition.ext
  simpa [addOne] using congrArg Nat.Partition.parts he

def weight (n d : ℕ) : ℤ :=
  if d ≤ n then (partitionCount (n - d) : ℤ) else 0

lemma weight_nonneg (n d : ℕ) : 0 ≤ weight n d := by
  unfold weight
  split <;> positivity

lemma weight_antitone (n : ℕ) : Antitone (weight n) := by
  intro a b hab
  by_cases h : b ≤ n
  · simp only [weight, if_pos h, if_pos (hab.trans h)]
    exact_mod_cast partition_monotone (show n - b ≤ n - a by omega)
  · simpa only [weight, if_neg h] using weight_nonneg n a

def pairSize (n k : ℕ) : ℤ :=
  weight n (2 * pentagonal (k : ℤ)) + weight n (2 * pentagonal (-(k : ℤ)))

lemma pair_nonneg (n k : ℕ) : 0 ≤ pairSize n k :=
  add_nonneg (weight_nonneg ..) (weight_nonneg ..)

lemma pair_antitone (n : ℕ) : Antitone (pairSize n) := by
  intro a b hab
  apply add_le_add
  · apply weight_antitone
    apply Nat.mul_le_mul_left
    apply pentagonal_strictMonoOn.monotoneOn
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact_mod_cast hab
  · apply weight_antitone
    apply Nat.mul_le_mul_left
    apply pentagonal_strictAntiOn.antitoneOn
    · exact neg_nonpos.mpr (Int.natCast_nonneg _)
    · exact neg_nonpos.mpr (Int.natCast_nonneg _)
    · exact neg_le_neg (by exact_mod_cast hab)

lemma term_eq (n : ℕ) (j : ℤ) :
    term n j = (j.negOnePow : ℤ) * weight n (2 * pentagonal j) := by
  unfold term weight
  split <;> simp

/-- Enlarging the interval adds the two endpoint terms with a common sign. -/
lemma sum_step (n m : ℕ) :
    (∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), term n j) =
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), term n j) +
        (((m + 1 : ℕ) : ℤ).negOnePow : ℤ) * pairSize n (m + 1) := by
  let k : ℤ := ((m + 1 : ℕ) : ℤ)
  have hI : Finset.Icc (-k) k =
      insert (-k) (insert k (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, k, Nat.cast_add, Nat.cast_one]
    omega
  have hk : k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by simp [k]
  have hnk : -k ∉ insert k (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc, k, Nat.cast_add, Nat.cast_one]
    omega
  rw [hI, Finset.sum_insert hnk, Finset.sum_insert hk, term_eq n (-k), term_eq n k,
    Int.negOnePow_neg]
  unfold pairSize
  dsimp only [k]
  ring

lemma alternating_bounds (S A : ℕ → ℤ) (hA : Antitone A) (hpos : ∀ i, 0 ≤ A i)
    (step : ∀ i : ℕ, S (i + 1) = S i + (((i + 1 : ℕ) : ℤ).negOnePow : ℤ) * A (i + 1))
    (r s : ℕ) : S (min (2 * r + 1) s) ≤ S s ∧ S s ≤ S (min (2 * r) s) := by
  have oddStep (i : ℕ) : S (2 * i + 1) = S (2 * i) - A (2 * i + 1) := by
    rw [step, show ((2 * i + 1 : ℕ) : ℤ) = 2 * (i : ℤ) + 1 by simp, Int.negOnePow_two_mul_add_one]
    simp [sub_eq_add_neg]
  have evenStep (i : ℕ) : S (2 * (i + 1)) = S (2 * i + 1) + A (2 * (i + 1)) := by
    have h := step (2 * i + 1)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
      show ((2 * (i + 1) : ℕ) : ℤ) = 2 * ((i + 1 : ℕ) : ℤ) by simp,
      Int.negOnePow_two_mul] at h
    simpa using h
  have cross (i : ℕ) : S (2 * i + 1) ≤ S (2 * i) := by
    rw [oddStep]
    exact sub_le_self _ (hpos _)
  have down : Antitone (fun i => S (2 * i)) := by
    apply antitone_nat_of_succ_le
    intro i
    change S (2 * (i + 1)) ≤ S (2 * i)
    rw [evenStep, oddStep]
    have := hA (show 2 * i + 1 ≤ 2 * (i + 1) by omega)
    omega
  have up : Monotone (fun i => S (2 * i + 1)) := by
    apply monotone_nat_of_le_succ
    intro i
    change S (2 * i + 1) ≤ S (2 * (i + 1) + 1)
    rw [oddStep (i + 1), evenStep]
    have := hA (show 2 * (i + 1) ≤ 2 * (i + 1) + 1 by omega)
    omega
  obtain ⟨k, hk | hk⟩ : ∃ k, s = 2 * k ∨ s = 2 * k + 1 := ⟨s/2, by omega⟩
  · subst s
    constructor
    · by_cases hr : 2 * r + 1 ≤ 2 * k
      · rw [min_eq_left hr]
        exact (up (show r ≤ k by omega)).trans (cross k)
      · rw [min_eq_right (by omega)]
    · by_cases hr : 2 * r ≤ 2 * k
      · rw [min_eq_left hr]
        exact down (show r ≤ k by omega)
      · rw [min_eq_right (by omega)]
  · subst s
    constructor
    · by_cases hr : 2 * r + 1 ≤ 2 * k + 1
      · rw [min_eq_left hr]
        exact up (show r ≤ k by omega)
      · rw [min_eq_right (by omega)]
    · by_cases hr : 2 * r ≤ 2 * k + 1
      · rw [min_eq_left hr]
        exact (cross k).trans (down (show r ≤ k by omega))
      · rw [min_eq_right (by omega)]

end PartitionTruncation

open PartitionTruncation OMA.S_oeis_a000009

theorem OMA.solution : OMA.R_oeis_a000009_R8_H2_R1_H2_R1.H1 := by
  intro n r
  let S (m : ℕ) := ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), term n j
  change S (min (2 * r + 1) n.sqrt) ≤ (strictPartitionCount n : ℤ) ∧
    (strictPartitionCount n : ℤ) ≤ S (min (2 * r) n.sqrt)
  rw [← full_sum n]
  exact alternating_bounds S (pairSize n) (pair_antitone n) (pair_nonneg n) (sum_step n) r n.sqrt

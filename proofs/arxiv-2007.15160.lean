import OMAStatements.S_arxiv_2007_15160

open Filter Asymptotics

namespace OMA.S_arxiv_2007_15160

lemma countFamily_error {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  have hratio : 0 < σ / a := div_pos hσ ha
  have hceil : 1 ≤ ⌈σ / a⌉₊ := Nat.ceil_pos.mpr hratio
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} =
      (Finset.Ico 1 ⌈σ / a⌉₊ : Set ℕ) := by
    ext n
    change (0 < n ∧ (n : ℝ) * a < σ) ↔ n ∈ Finset.Ico 1 ⌈σ / a⌉₊
    rw [Finset.mem_Ico, Nat.lt_ceil, lt_div_iff₀ ha, Nat.succ_le_iff]
  rw [countFamily, hset, Set.ncard_coe_finset, Nat.card_Ico, Nat.cast_sub hceil, Nat.cast_one]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Nat.le_ceil (σ / a)]
  · linarith [Nat.ceil_lt_add_one hratio.le]

lemma scaled_countFamily_error {a M σ : ℝ} (ha : 0 < a) (hM : 0 < M) (hσ : 0 < σ) :
    |countFamily (a / M) σ - M * σ / a| ≤ 1 := by
  simpa only [div_div_eq_mul_div, mul_comm σ M] using
    countFamily_error (div_pos ha hM) hσ

lemma cornerSine_pos_of_lt_half {q m : ℕ} (hq : 1 ≤ q) (hm : m < q / 2) :
    0 < cornerSine q m := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hmNat : 2 * m + 1 < 2 * q := by omega
  have hmR : 2 * (m : ℝ) + 1 < 2 * (q : ℝ) := by exact_mod_cast hmNat
  unfold cornerSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (q : ℝ))]
    simpa only [mul_comm Real.pi] using mul_lt_mul_of_pos_right hmR Real.pi_pos

lemma corner_sum_error {q : ℕ} {M σ : ℝ} (hq : 1 ≤ q) (hM : 0 < M) (hσ : 0 < σ) :
    |(∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ) -
      (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m))| ≤ ((q / 2 : ℕ) : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.range (q / 2), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      exact scaled_countFamily_error
        (mul_pos Real.pi_pos (cornerSine_pos_of_lt_half hq (Finset.mem_range.mp hm))) hM hσ
    _ = _ := by simp

end OMA.S_arxiv_2007_15160

open OMA.S_arxiv_2007_15160

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _hqr M hM
  apply isBigO_iff.mpr
  refine ⟨(((q * r) % 2 : ℕ) : ℝ) + ((q / 2 : ℕ) : ℝ) + ((r / 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
  have hσpos : 0 < σ := zero_lt_one.trans_le hσ
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  rw [edgeCount, add_sub_add_comm, add_sub_add_comm, ← mul_sub]
  have hParity :
      |(((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi)| ≤
        (((q * r) % 2 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (scaled_countFamily_error Real.pi_pos hM hσpos)
        (Nat.cast_nonneg ((q * r) % 2))
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hParity (corner_sum_error hq hM hσpos)))
    (corner_sum_error hr hM hσpos))

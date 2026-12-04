import OMAStatements.S_arxiv_2006_13083

open Polynomial
open scoped BigOperators
open OMA.S_arxiv_2006_13083 (integerCoeff)

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  have coeff_pow_eq_zero_of_X_dvd {g : Polynomial ℤ} (hg : X ∣ g)
      {j k : ℕ} (hjk : j < k) : (g ^ k).coeff j = 0 := by
    obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hg k
    rw [hq, coeff_X_pow_mul', if_neg (not_le_of_gt hjk)]
  intro f hf j
  by_cases hj : 0 ≤ j
  · rcases hf with hf | hf
    · refine ⟨0, j.toNat + 1, fun n hn => ?_⟩
      have hz := coeff_pow_eq_zero_of_X_dvd (X_dvd_iff.mpr hf) (Nat.lt_of_succ_le hn)
      simp [integerCoeff, hj, hz]
    · let g := f - 1
      have hg : X ∣ g := X_dvd_iff.mpr (by simp [g, hf])
      have hfg : f = g + 1 := (sub_add_cancel f 1).symm
      refine ⟨∑ k ∈ Finset.range (j.toNat + 1),
        C ((g ^ k).coeff j.toNat : ℚ) *
          (descPochhammer ℚ k * C ((k.factorial : ℚ)⁻¹)),
        j.toNat, fun n hn => ?_⟩
      have hcoeff : (f ^ n).coeff j.toNat =
          ∑ k ∈ Finset.range (j.toNat + 1), (g ^ k).coeff j.toNat * (n.choose k : ℤ) := by
        rw [hfg, add_pow]
        simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast]
        symm
        refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hn)) ?_
        intro k _ hk
        have hjk : j.toNat < k := by
          simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hk
        rw [coeff_pow_eq_zero_of_X_dvd hg hjk, zero_mul]
      rw [integerCoeff, if_pos hj, hcoeff, eval_finsetSum]
      push_cast
      simp only [eval_mul, eval_C, ← div_eq_mul_inv, ← Nat.cast_choose_eq_descPochhammer_div]
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, hj]

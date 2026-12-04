import OMAStatements.S_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hrne hn
  have hnorm (k : ℕ) : ‖r ^ k‖ = 1 := by
    rw [norm_pow, hr, one_pow]
  have hgeom : (∑ j ∈ Finset.range n, r ^ (s + j)) * (r - 1) =
      r ^ s * (r ^ n - 1) := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hbound : ‖(∑ j ∈ Finset.range n, r ^ (s + j))‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom, norm_mul, hnorm, one_mul]
    simpa only [hnorm, norm_one, one_add_one_eq_two] using norm_sub_le (r ^ n) (1 : ℂ)
  have hrpos : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrne)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_div, Complex.norm_natCast, mul_comm (n : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hrpos).2 hbound) hnpos.le

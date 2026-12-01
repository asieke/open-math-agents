import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

/-! A saving of one power in the `m`th moment gives a saving of `1 / m` in the exponent. -/

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  intro f hf
  obtain ⟨m, A, hm, h⟩ := hf
  have hm₀ : m ≠ 0 := by omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm₀
  refine ⟨1 / (m : ℝ), by positivity, (A : ℝ) + 1, ?_⟩
  intro B
  have he : (3 - 1 / (m : ℝ)) * m = ((3 * m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * m)]
    push_cast
    field_simp [hmpos.ne']
  have hA : (A : ℝ) ≤ ((A : ℝ) + 1) ^ m :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg A)) hm₀)
  apply le_of_pow_le_pow_left₀ hm₀ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg B), he, Real.rpow_natCast]
  calc
    (f B : ℝ) ^ m ≤ (A : ℝ) * (B : ℝ) ^ (3 * m - 1) := by exact_mod_cast h B
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

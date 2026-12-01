import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

open OMA.S_opg_long_rainbow_arithemtic_progressions

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, h⟩
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨(a : ℝ)⁻¹, (b : ℝ) + 1, inv_pos.mpr ha', by positivity, ?_⟩
  intro k hk
  obtain ⟨hl, hu⟩ := h k hk
  constructor
  · rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ ha', mul_comm]
    exact_mod_cast hl
  · exact_mod_cast hu.trans (Nat.mul_le_mul_right (k ^ 2) (Nat.le_succ b))

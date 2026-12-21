import OMAStatements.S_mo_439102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439102.main := by
  intro r L θ hr hrL hθ hθπ
  have hL : 0 < L := hr.trans hrL
  have hw : 0 < r / L := div_pos hr hL
  have hw1 : 0 < 1 - r / L := by rw [sub_pos, div_lt_one hL]; exact hrL
  have hmem1 : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have h := strictConcaveOn_sin_Icc.2 hmem1 hmem0 (by positivity : θ / 2 ≠ 0) hw hw1 (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h
  have e : r / L * (θ / 2) = r * θ / (2 * L) := by field_simp
  rw [e] at h
  have h2 := mul_lt_mul_of_pos_left h (by linarith : 0 < 2 * L)
  calc 2 * r * Real.sin (θ / 2) = 2 * L * (r / L * Real.sin (θ / 2)) := by field_simp
    _ < 2 * L * Real.sin (r * θ / (2 * L)) := h2

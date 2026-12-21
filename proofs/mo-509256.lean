import OMAStatements.S_mo_509256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509256.main := by
  intro R hR
  have hR0 : R ≠ 0 := hR.ne'
  refine ⟨fun y => Real.sin (y / R), fun y => ?_, ⟨Real.pi * R / 2, ?_⟩, fun y hy => ?_⟩
  · show Real.sin ((y + Real.pi * R) / R) = -Real.sin (y / R)
    rw [add_div, mul_div_assoc, div_self hR0, mul_one, Real.sin_add_pi]
  · show Real.sin (Real.pi * R / 2 / R) ≠ 0
    rw [show Real.pi * R / 2 / R = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    exact one_ne_zero
  · have h1 : ∀ y, HasDerivAt (fun y => Real.sin (y / R)) (Real.cos (y / R) * (1 / R)) y := by
      intro y
      have := ((hasDerivAt_id y).div_const R).sin
      simpa using this
    have hd1 : deriv (fun y => Real.sin (y / R)) = fun y => Real.cos (y / R) * (1 / R) :=
      funext fun y => (h1 y).deriv
    have h2 : ∀ y, HasDerivAt (fun y => Real.cos (y / R) * (1 / R))
        (-Real.sin (y / R) * (1 / R) * (1 / R)) y := by
      intro y
      have := (((hasDerivAt_id y).div_const R).cos).mul_const (1 / R)
      simpa using this
    have hd2 : deriv (deriv (fun y => Real.sin (y / R))) y =
        -Real.sin (y / R) * (1 / R) * (1 / R) := by
      rw [hd1]
      exact (h2 y).deriv
    rw [hd2, hd1, Real.tan_eq_sin_div_cos]
    field_simp
    ring

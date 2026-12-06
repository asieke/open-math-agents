import OMAStatements.S_mo_311890
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace OMA.S_mo_311890

theorem hasDerivAt_Q (x : ℝ) : HasDerivAt Q (-(Real.sinh x) / Real.cosh x ^ 2) x := by
  have := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  exact this

theorem deriv_Q : deriv Q = fun x => -(Real.sinh x) / Real.cosh x ^ 2 := by
  funext x
  exact (hasDerivAt_Q x).deriv

theorem hasDerivAt_dQ (x : ℝ) :
    HasDerivAt (fun x => -(Real.sinh x) / Real.cosh x ^ 2)
      ((-(Real.cosh x) * Real.cosh x ^ 2 - (-(Real.sinh x)) * (2 * Real.cosh x * Real.sinh x))
        / (Real.cosh x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun x => -(Real.sinh x)) (-(Real.cosh x)) x :=
    (Real.hasDerivAt_sinh x).neg
  have h2 : HasDerivAt (fun x => Real.cosh x ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    refine ((Real.hasDerivAt_cosh x).fun_pow 2).congr_deriv ?_
    push_cast
    ring
  exact h1.div h2 (pow_ne_zero 2 (Real.cosh_pos x).ne')

end OMA.S_mo_311890

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv (fun x => (Real.cosh_pos x).ne')
  · intro x
    rw [OMA.S_mo_311890.deriv_Q, (OMA.S_mo_311890.hasDerivAt_dQ x).deriv]
    unfold OMA.S_mo_311890.Q
    have hc := (Real.cosh_pos x).ne'
    have hs := Real.cosh_sq x
    field_simp
    nlinarith [hs]
  · rw [OMA.S_mo_311890.deriv_Q]
    simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · apply tendsto_inv_atTop_zero.comp
    have h : Tendsto (fun x : ℝ => Real.exp x / 2) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun x => ?_) h
    rw [Real.cosh_eq]
    have := Real.exp_pos (-x)
    linarith

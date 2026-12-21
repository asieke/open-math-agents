import OMAStatements.S_mo_251609
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_251609.main := by
  intro d S E1 E2
  have hw : ∀ x : Fin d → ℤ,
      Tendsto (fun s : ℝ => OMA.S_mo_251609.gaussianWeight s x) atTop (𝓝 1) := by
    intro x
    have h0 : Tendsto (fun s : ℝ => -(OMA.S_mo_251609.sqNorm x) / s ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h1 := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h1
    exact h1
  have hs : Tendsto (fun s : ℝ => ∑ x ∈ S, (E1 x - E2 x) * OMA.S_mo_251609.gaussianWeight s x)
      atTop (𝓝 (∑ x ∈ S, (E1 x - E2 x) * 1)) :=
    tendsto_finsetSum S (fun x _ => tendsto_const_nhds.mul (hw x))
  simp only [mul_one] at hs
  exact hs

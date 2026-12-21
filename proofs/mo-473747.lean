import OMAStatements.S_mo_473747
import Mathlib

open OMA.S_mo_473747 in
theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro V _ _ _ Q hQ I _ _ e f a
  set B := QuadraticMap.associated (R := ℝ) Q with hB
  have hld : ∀ v, lineDeriv ℝ (⇑f) a v = f v := fun v => by
    have h := ((LinearMap.toContinuousLinearMap f).hasFDerivAt (x := a)).hasLineDerivAt v
    simpa using h.lineDeriv
  have hdot : ∀ u v : V, dot Q (CliffordAlgebra.ι Q u) (CliffordAlgebra.ι Q v) =
      algebraMap ℝ (CliffordAlgebra Q) (B u v) := by
    intro u v
    rw [dot, CliffordAlgebra.ι_mul_ι_add_swap, hB, QuadraticMap.associated_apply,
      Algebra.smul_def, ← map_mul]
    congr 1
  have hcoef : ∀ i (y : V), B (reciprocalFrame Q hQ e i) y = e.repr y i := by
    intro i y
    conv_lhs => rw [← e.sum_repr y]
    simp only [map_sum, map_smul, reciprocalFrame, hB,
      LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : doranTrace Q hQ e f a =
      algebraMap ℝ (CliffordAlgebra Q) (Matrix.trace (LinearMap.toMatrix e e f)) := by
    simp only [doranTrace, divergence, hld, hdot, hcoef, ← map_sum, Matrix.trace,
      Matrix.diag, LinearMap.toMatrix_apply]
  refine ⟨?_, key⟩
  rw [key, LinearMap.trace_eq_matrix_trace ℝ e]

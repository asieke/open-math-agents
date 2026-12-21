import OMAStatements.S_mo_37779
import Mathlib

open OMA.S_mo_37779 in
theorem OMA.solution : type_of% @OMA.S_mo_37779.main := by
  intro n A hA
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  have h1 : U * U.transpose = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hA.eigenvectorUnitary.2
    simpa [hUdef, Matrix.star_eq_conjTranspose] using this
  have h2 : U.transpose * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA.eigenvectorUnitary.2
    simpa [hUdef, Matrix.star_eq_conjTranspose] using this
  have hD : U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
    have hs := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hs
    simpa [hUdef, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  refine ⟨U, h1, h2, ?_, ?_⟩
  · have : U.det * U.det = 1 := by
      have := congrArg Matrix.det h1
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    have h0 : |U.det| * |U.det| = 1 := by rw [← abs_mul, this, abs_one]
    nlinarith [abs_nonneg U.det]
  · refine ⟨fun i t => Real.exp (hA.eigenvalues i * t * t), fun w => ?_⟩
    rw [← Real.exp_sum]
    have : (U.mulVec w) ⬝ᵥ (A.mulVec (U.mulVec w)) = w ⬝ᵥ ((U.transpose * A * U).mulVec w) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ U.transpose,
        Matrix.vecMul_transpose]
    show Real.exp _ = _
    rw [this, hD]
    simp [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring

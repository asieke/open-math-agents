import OMAStatements.S_mo_410566
import Mathlib.LinearAlgebra.Matrix.SchurComplement

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  have hu : IsUnit A11.det := isUnit_iff_ne_zero.mpr hA
  let _ : Invertible A11 := Matrix.invertibleOfIsUnitDet A11 hu
  have h1 := Matrix.det_fromBlocks₁₁ A11 (Matrix.replicateCol Unit a12)
    (Matrix.replicateRow Unit a21) (Matrix.of fun (_ : Unit) (_ : Unit) => α)
  have h3 : (OMA.S_mo_410566.blockA A11 a12 a21 α).det = _ := h1
  rw [h3] at hdet
  have hs := (mul_eq_zero.mp hdet).resolve_left hA
  rw [Matrix.det_unique] at hs
  have h2 : α - dotProduct a21 (Matrix.mulVec A11⁻¹ a12) = 0 := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.replicateRow,
      Matrix.replicateCol, Matrix.sub_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_sum_type] at hs
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum, Finset.sum_mul] at hs ⊢
    rw [Finset.sum_comm] at hs
    simpa [mul_assoc] using hs
  have hinv : Matrix.mulVec A11⁻¹ (Matrix.mulVec A11 v1) = v1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A11 hu, Matrix.one_mulVec]
  constructor
  · intro h
    funext i
    have := congrFun h (Sum.inl i)
    simpa [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Matrix.replicateCol] using this
  · intro h
    have hv : Matrix.mulVec A11 v1 = -a12 := eq_neg_of_add_eq_zero_left h
    rw [hv, Matrix.mulVec_neg] at hinv
    ext i
    rcases i with i | u
    · have := congrFun h i
      simpa [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Matrix.replicateCol] using this
    · have h4 : dotProduct a21 v1 = - dotProduct a21 (Matrix.mulVec A11⁻¹ a12) := by
        rw [← dotProduct_neg, ← hinv]
      have h6 : dotProduct a21 v1 + α = 0 := by linarith
      simpa [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Matrix.replicateRow] using h6

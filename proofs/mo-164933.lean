import OMAStatements.S_mo_164933

open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  have hT : (OMA.S_mo_164933.stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    unfold OMA.S_mo_164933.stackedDesign
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.one_apply, eq_comm]
  have hW : (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold OMA.S_mo_164933.stackedCov
    rw [Matrix.inv_kronecker, inv_one]
  have hA : (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹
      = S⁻¹ ⊗ₖ Xᵀ := by
    rw [hT, hW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB : (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹
      * OMA.S_mo_164933.stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hA]
    unfold OMA.S_mo_164933.stackedDesign
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hC : ((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹
      * OMA.S_mo_164933.stackedDesign X)⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    rw [hB, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv S hS]
  have hD : ((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹
      * OMA.S_mo_164933.stackedDesign X)⁻¹ * (OMA.S_mo_164933.stackedDesign X)ᵀ
      * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
    rw [hC, Matrix.mul_assoc _ (OMA.S_mo_164933.stackedDesign X)ᵀ, hA,
      ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv S hS]
  refine ⟨fun k j => ?_, fun k j₁ j₂ => ?_⟩
  · unfold OMA.S_mo_164933.glsEstimate OMA.S_mo_164933.olsEstimate
    rw [hD]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_eq_single k (fun b hb => by simp [Ne.symm hb])]
    simp
  · unfold OMA.S_mo_164933.glsCov
    rw [hC, Matrix.kronecker_apply]

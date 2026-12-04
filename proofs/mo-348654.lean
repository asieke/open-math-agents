import OMAStatements.S_mo_348654

open scoped Matrix

namespace OMA.S_mo_348654

lemma rotation_continuous : Continuous axisRotation := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Real.continuous_cos, Real.continuous_sin, continuous_const]
  exact Real.continuous_sin.neg

lemma rotation_zero : axisRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation]

lemma rotation_orthogonal (θ : ℝ) : (axisRotation θ)ᵀ * axisRotation θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, axisRotation] <;>
    nlinarith only [Real.sin_sq_add_cos_sq θ]

lemma rotation_det (θ : ℝ) : (axisRotation θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [axisRotation]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

lemma rotations_commute (α β : ℝ) :
    axisRotation α * axisRotation β = axisRotation β * axisRotation α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, axisRotation] <;> ring

end OMA.S_mo_348654

open OMA.S_mo_348654

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  refine ⟨rotation_continuous.comp (continuous_id.mul continuous_const),
    rotation_continuous.comp (continuous_id.mul continuous_const), rotation_zero, ?_⟩
  intro t
  exact ⟨rotation_orthogonal (t * α), rotation_det (t * α),
    rotation_orthogonal (t * β), rotation_det (t * β), rotations_commute (t * α) (t * β)⟩

import OMAStatements.S_mo_354645

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  let bc : ℝ := ∫ z : ℝ, b z * c z
  let df : ℝ := ∫ y : ℝ, d y * f y
  have innerLeft (z : ℝ) : (∫ y : ℝ, (c z * d y) * f y) = c z * df := by
    change _ = c z * (∫ y : ℝ, d y * f y)
    rw [← MeasureTheory.integral_const_mul (c z) (fun y : ℝ => d y * f y)]
    apply congrArg (MeasureTheory.integral MeasureTheory.volume)
    funext y
    exact mul_assoc (c z) (d y) (f y)
  have innerRight (y : ℝ) :
      (∫ z : ℝ, (a x * b z) * (c z * d y)) = (a x * d y) * bc := by
    change _ = (a x * d y) * (∫ z : ℝ, b z * c z)
    rw [← MeasureTheory.integral_const_mul (a x * d y) (fun z : ℝ => b z * c z)]
    apply congrArg (MeasureTheory.integral MeasureTheory.volume)
    funext z
    ring
  simp_rw [innerLeft, innerRight]
  calc
    (∫ z : ℝ, (a x * b z) * (c z * df)) = (a x * df) * bc := by
      change _ = (a x * df) * (∫ z : ℝ, b z * c z)
      rw [← MeasureTheory.integral_const_mul (a x * df) (fun z : ℝ => b z * c z)]
      apply congrArg (MeasureTheory.integral MeasureTheory.volume)
      funext z
      ring
    _ = (a x * bc) * df := by ring
    _ = (∫ y : ℝ, ((a x * d y) * bc) * f y) := by
      change (a x * bc) * (∫ y : ℝ, d y * f y) = _
      rw [← MeasureTheory.integral_const_mul (a x * bc) (fun y : ℝ => d y * f y)]
      apply congrArg (MeasureTheory.integral MeasureTheory.volume)
      funext y
      ring

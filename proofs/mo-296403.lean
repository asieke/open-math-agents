import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hp_one
  have hmin : 0 ≤ min p (1 - p) := le_min hp (sub_nonneg.mpr hp_one)
  constructor
  · intro c
    have htriangle : 1 ≤ |1 - c| + |c| := by
      simpa only [sub_add_cancel, abs_one] using abs_add_le (1 - c) c
    calc
      min p (1 - p) = min p (1 - p) * 1 := (mul_one _).symm
      _ ≤ min p (1 - p) * (|1 - c| + |c|) :=
        mul_le_mul_of_nonneg_left htriangle hmin
      _ ≤ p * |1 - c| + (1 - p) * |c| := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · by_cases h : p ≤ 1 - p
    · exact ⟨0, by simp [min_eq_left h]⟩
    · have h' : 1 - p ≤ p := (lt_of_not_ge h).le
      exact ⟨1, by simp [min_eq_right h']⟩

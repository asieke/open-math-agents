import OMAStatements.S_mo_248557

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X inst p q a b ha hb
  constructor
  · intro x y
    have hpx : dist p q ≤ dist x p + dist x q := by
      simpa only [dist_comm p x] using dist_triangle p x q
    have hxy := dist_triangle x y q
    have hdist : dist p q ≤ dist x y + (dist x p + dist y q) := by
      linarith only [hpx, hxy]
    calc
      min a b * dist p q ≤ min a b * (dist x y + (dist x p + dist y q)) :=
        mul_le_mul_of_nonneg_left hdist (le_min ha hb)
      _ = min a b * dist x y + min a b * (dist x p + dist y q) := mul_add _ _ _
      _ ≤ a * dist x y + b * (dist x p + dist y q) :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) dist_nonneg)
          (mul_le_mul_of_nonneg_right (min_le_right a b) (add_nonneg dist_nonneg dist_nonneg))
  · rcases le_total a b with hab | hba
    · exact ⟨p, q, by simp [min_eq_left hab]⟩
    · exact ⟨p, p, by simp [min_eq_right hba]⟩

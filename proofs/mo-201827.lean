import OMAStatements.S_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  have hmax : max |x| |x - t| = |x - t / 2| + t / 2 := by
    rcases le_total x (t / 2) with h | h
    · have hxt : x - t ≤ 0 := by linarith
      have hmid : x - t / 2 ≤ 0 := sub_nonpos.mpr h
      have hdist : |x| ≤ |x - t| := by
        rw [abs_of_nonpos hxt, abs_le]
        constructor <;> linarith
      rw [max_eq_right hdist, abs_of_nonpos hxt, abs_of_nonpos hmid]
      ring
    · have hx : 0 ≤ x := by linarith
      have hmid : 0 ≤ x - t / 2 := sub_nonneg.mpr h
      have hdist : |x - t| ≤ |x| := by
        rw [abs_of_nonneg hx, abs_le]
        constructor <;> linarith
      rw [max_eq_left hdist, abs_of_nonneg hx, abs_of_nonneg hmid]
      ring
  calc
    (|x| + s ≤ 1 ∧ |x - t| + s ≤ 1) ↔ max |x| |x - t| ≤ 1 - s := by
      rw [max_le_iff]
      simp only [le_sub_iff_add_le]
    _ ↔ |x - t / 2| + s ≤ 1 - t / 2 := by
      rw [hmax]
      constructor <;> intro h <;> linarith

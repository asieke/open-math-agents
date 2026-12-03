import OMAStatements.S_mo_254138

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  have positivePart (d : ℝ) : 2 * max d 0 = |d| + d := by
    rcases le_total d 0 with h | h
    · simp [max_eq_right h, abs_of_nonpos h]
    · rw [max_eq_left h, abs_of_nonneg h, two_mul]
  calc
    2 * (∑ i ∈ Finset.range n, max (x (i + 1) - x i) 0) =
        ∑ i ∈ Finset.range n, (|x (i + 1) - x i| + (x (i + 1) - x i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => positivePart (x (i + 1) - x i))
    _ = (∑ i ∈ Finset.range n, |x (i + 1) - x i|) + x n - x 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub x n, add_sub_assoc]

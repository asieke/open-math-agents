import OMAStatements.S_mo_330312

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hprojection hunitary j
  calc
    (∑ i, u i j) = ∑ i, Matrix.conjTranspose u j i * u i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_apply, (hprojection i j).1, (hprojection i j).2]
    _ = (Matrix.conjTranspose u * u) j j := by rw [Matrix.mul_apply]
    _ = 1 := by rw [hunitary, Matrix.one_apply_eq]

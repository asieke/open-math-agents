import OMAStatements.S_mo_438471

open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A h
    have h00 : A 0 0 = 0 := by
      have he : A 0 0 = -A 0 0 := by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrArg (fun M : Mat => M 0 0) h
      linarith
    have h11 : A 1 1 = 0 := by
      have he : A 1 1 = -A 1 1 := by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrArg (fun M : Mat => M 1 1) h
      linarith
    have h10 : A 1 0 = -A 0 1 := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrArg (fun M : Mat => M 0 1) h
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.smul_apply, h00, h11, h10]
    · rw [Matrix.det_fin_two, h00, h11, h10]
      ring
  · ext t
    change (0 < t ∨ t < 0) ↔ t ≠ 0
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩

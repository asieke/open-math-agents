import OMAStatements.S_mo_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  · intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |(1 - |x - 1|) - (1 - |y - 1|)| = |(|y - 1| - |x - 1|)| := by
        congr 1
        ring
      _ ≤ |(y - 1) - (x - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x - y| := by
        rw [show (y - 1) - (x - 1) = y - x by ring, abs_sub_comm]

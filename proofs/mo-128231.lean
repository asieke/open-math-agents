import OMAStatements.S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hNonexpanding hShift hBound x y hSharp
  apply le_antisymm (hNonexpanding x y)
  calc
    dist x y = |I x - I y| := hSharp.symm
    _ = |I (φ x) - I (φ y)| := by
      rw [hShift x, hShift y, add_sub_add_right_eq_sub]
    _ ≤ dist (φ x) (φ y) := hBound (φ x) (φ y)

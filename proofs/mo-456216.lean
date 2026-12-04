import OMAStatements.S_mo_456216

open OMA.S_mo_456216 (iterateDist)

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have diagonal (a : X → X) : iterateDist a a = 0 := by
    refine le_antisymm ?_ zero_le
    unfold iterateDist
    exact iSup_le fun x => iSup_le fun n => (edist_self ((a^[n]) x)).le
  have point_le (a b : X → X) (x : X) (n : ℕ) :
      edist ((a^[n]) x) ((b^[n]) x) ≤ iterateDist a b := by
    unfold iterateDist
    exact le_iSup_of_le x (le_iSup (fun k : ℕ => edist ((a^[k]) x) ((b^[k]) x)) n)
  refine ⟨diagonal f, ?_, ?_, ?_⟩
  · simp only [iterateDist, edist_comm]
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    exact (edist_triangle _ ((g^[n]) x) _).trans
      (add_le_add (point_le f g x n) (point_le g h x n))
  · constructor
    · intro hzero
      funext x
      have hx := point_le f g x 1
      rw [hzero, Function.iterate_one, Function.iterate_one] at hx
      exact edist_eq_zero.mp (le_antisymm hx zero_le)
    · rintro rfl
      exact diagonal f

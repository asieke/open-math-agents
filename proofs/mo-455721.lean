import OMAStatements.S_mo_455721

open OMA.S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hinv₁ : inverse (1, 0) = (-1, 0) := by
    norm_num [inverse]
  have hinv₂ : inverse (0, 1) = (0, -1) := by
    norm_num [inverse]
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [hinv₁, hinv₂, mul]
  · have hball : ballOne = ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℚ × ℤ)) := by
      ext p
      simp only [ballOne, generators, Finset.image_insert, Finset.image_singleton, hinv₁, hinv₂,
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    rw [hball]
    decide +kernel

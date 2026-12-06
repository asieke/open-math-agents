import OMAStatements.S_mo_273014

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    norm_num
  · rintro u ⟨hu1, hu2⟩
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1.le
    have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1
    have key : ∀ t, OMA.S_mo_273014.radialSq u t
        = 1 / 64 - Real.sqrt (1 - u ^ 2) * t / 4 + t ^ 2 := by
      intro t
      unfold OMA.S_mo_273014.radialSq
      nlinarith [hs2]
    refine ⟨Real.sqrt (1 - u ^ 2) / 4, by positivity, ?_, ?_⟩
    · rw [key]; ring
    · rintro t ⟨ht1, ht2⟩
      rw [key]
      constructor
      · nlinarith [sq_nonneg (t - Real.sqrt (1 - u ^ 2) / 8)]
      · nlinarith

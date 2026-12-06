import OMAStatements.S_mo_233413

theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨mul, h⟩
  have hl : OMA.S_mo_233413.leftHalf (1 : OMA.S_mo_233413.I)
      = OMA.S_mo_233413.rightHalf (0 : OMA.S_mo_233413.I) := by
    apply Subtype.ext
    simp [OMA.S_mo_233413.leftHalf, OMA.S_mo_233413.rightHalf]
  have h1 := (h (ContinuousMap.const _ (0 : OMA.S_mo_233413.I))
    (ContinuousMap.const _ (1 : OMA.S_mo_233413.I)) 1).1
  have h2 := (h (ContinuousMap.const _ (0 : OMA.S_mo_233413.I))
    (ContinuousMap.const _ (1 : OMA.S_mo_233413.I)) 0).2
  rw [hl] at h1
  rw [h1] at h2
  have := congrArg Subtype.val h2
  simp at this

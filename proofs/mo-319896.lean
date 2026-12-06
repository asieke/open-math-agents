import OMAStatements.S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  constructor
  · intro i h x
    funext j
    have e1 : i ≠ i + 1 + 1 := by omega
    have e2 : i + 1 + 1 ≠ i := by omega
    have e3 : i ≠ i + 1 := by omega
    have e4 : i + 1 ≠ i := by omega
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : j.val = i
    · simp [h0, e1, e2, e3, e4]
      exact (hd _ _ _).symm
    · by_cases h1 : j.val = i + 1
      · simp [h1, e1, e2, e3, e4]
      · by_cases h2 : j.val = i + 2
        · simp [h2, e1, e2, e3, e4]
        · simp [h0, h1, h2, e1, e2, e3, e4]
  · intro i j hi hj x hij
    funext k
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : k.val = i
    · simp [h0]; split_ifs <;> first | omega | rfl
    · by_cases h1 : k.val = i + 1
      · simp [h1]; split_ifs <;> first | omega | rfl
      · by_cases h2 : k.val = j
        · simp [h2]; split_ifs <;> first | omega | rfl
        · by_cases h3 : k.val = j + 1
          · simp [h3]; split_ifs <;> first | omega | rfl
          · simp [h0, h1, h2, h3]

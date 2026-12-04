import OMAStatements.S_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by
    simpa only [mul_one] using hf 1
  have h4 : f 4 = f 1 := by
    have h : (2 : ZMod 5) * 2 = 4 := by decide
    calc
      f 4 = f 2 := by simpa only [h] using hf 2
      _ = f 1 := h2
  have h3 : f 3 = f 1 := by
    have h : (2 : ZMod 5) * 4 = 3 := by decide
    calc
      f 3 = f 4 := by simpa only [h] using hf 4
      _ = f 1 := h4
  fin_cases x
  · exact (hx rfl).elim
  · rfl
  · exact h2
  · exact h3
  · exact h4

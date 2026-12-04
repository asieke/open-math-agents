import OMAStatements.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d ha hb hc _ hdet
  have hsum : a * (a + d) = 2 := by
    linear_combination ha + hdet
  have hsum_ne : a + d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsum
    norm_num at hsum
  have hb_zero : b = 0 := (mul_eq_zero.mp hb).resolve_right hsum_ne
  have hc_zero : c = 0 := (mul_eq_zero.mp hc).resolve_right hsum_ne
  have ha_sq : a ^ 2 = 1 := by simpa [hb_zero] using ha
  have had : a * d = 1 := by simpa [hb_zero] using hdet
  have hfactor : (a - 1) * (a + 1) = 0 := by
    linear_combination ha_sq
  rcases mul_eq_zero.mp hfactor with hpos | hneg
  · have ha_one : a = 1 := sub_eq_zero.mp hpos
    have hd_one : d = 1 := by simpa [ha_one] using had
    exact Or.inl ⟨ha_one, hb_zero, hc_zero, hd_one⟩
  · have ha_neg : a = -1 := by linear_combination hneg
    have hd_neg : d = -1 := by
      rw [ha_neg] at had
      linear_combination -had
    exact Or.inr ⟨ha_neg, hb_zero, hc_zero, hd_neg⟩

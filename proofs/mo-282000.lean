import OMAStatements.S_mo_282000

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst a
      by_cases hc : c = 0
      · subst c
        exact ⟨b, d, 0, 1, by simp, by simp, by simp, by simp⟩
      · have hbc : b * c = 0 := by simpa using h.symm
        have hb : b = 0 := (mul_eq_zero.mp hbc).resolve_right hc
        subst b
        refine ⟨0, c, 1, d / c, by simp, by simp, by simp, ?_⟩
        rw [mul_comm c, div_mul_cancel₀ _ hc]
    · refine ⟨a, c, 1, b / a, by simp, ?_, by simp, ?_⟩
      · rw [mul_comm a, div_mul_cancel₀ _ ha]
      · rw [← mul_div_assoc]
        apply (eq_div_iff ha).2
        simpa only [mul_comm d a, mul_comm c b] using h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring

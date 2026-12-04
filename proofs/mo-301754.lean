import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hden : 0 < 1 + a := by linarith
  constructor
  · intro heq
    by_cases hsign : 0 ≤ g + w
    · rw [max_eq_right hsign] at heq
      have hsum : f + g = (1 + a) * (g + w) := by
        linear_combination -heq
      have hf : 0 ≤ f + g := hsum ▸ mul_nonneg hden.le hsign
      rw [if_pos hf]
      apply (eq_div_iff hden.ne').2
      linear_combination heq
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hsign)), mul_zero, add_zero] at heq
      have hf : ¬ 0 ≤ f + g := by linarith
      rw [if_neg hf]
      exact heq
  · intro hw
    by_cases hf : 0 ≤ f + g
    · rw [if_pos hf] at hw
      have hmul : w * (1 + a) = f - a * g := (eq_div_iff hden.ne').1 hw
      have hsum : g + w = (f + g) / (1 + a) := by
        apply (eq_div_iff hden.ne').2
        linear_combination hmul
      have hsign : 0 ≤ g + w := by
        rw [hsum]
        exact div_nonneg hf hden.le
      rw [max_eq_right hsign]
      linear_combination hmul
    · rw [if_neg hf] at hw
      have hsign : g + w ≤ 0 := by linarith
      rw [max_eq_left hsign, mul_zero, add_zero]
      exact hw

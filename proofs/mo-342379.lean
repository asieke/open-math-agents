import OMAStatements.S_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d hε hlt hac had hbc hbd
  have hac' : 1 / 2 < a * c := by
    have h := (abs_le.mp hac).2
    linarith
  have hbd' : 1 / 2 < b * d := by
    have h := (abs_le.mp hbd).2
    linarith
  have hdiag : (1 / 2 : ℝ) * (1 / 2) < (a * c) * (b * d) := calc
    (1 / 2 : ℝ) * (1 / 2) < (a * c) * (1 / 2) :=
      mul_lt_mul_of_pos_right hac' (by norm_num)
    _ < (a * c) * (b * d) := mul_lt_mul_of_pos_left hbd' (by linarith)
  have hoff : |(a * d) * (b * c)| < (1 / 2 : ℝ) * (1 / 2) := calc
    |(a * d) * (b * c)| = |a * d| * |b * c| := abs_mul _ _
    _ ≤ ε * ε := mul_le_mul had hbc (abs_nonneg _) hε
    _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left hlt.le hε
    _ < (1 / 2) * (1 / 2) := mul_lt_mul_of_pos_right hlt (by norm_num)
  have hprod : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  rw [← hprod] at hoff
  exact (not_lt_of_ge (le_abs_self _)) (hoff.trans hdiag)

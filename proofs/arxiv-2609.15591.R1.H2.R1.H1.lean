import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V _ _ G _ hG hcolor
  obtain ⟨σ, hσ, hbound⟩ := h d hd V G hG hcolor
  refine ⟨σ, hσ, ?_⟩
  intro μ hμ
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnonneg : 0 ≤ (d : ℝ) - 1 := by linarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hnonneg, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact hbound (μ ^ 2) (hμ.pow 2)

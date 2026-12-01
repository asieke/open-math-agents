import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V _ _ G _ hG hc
  obtain ⟨σ, hs, bound⟩ := h d hd V G hG hc
  refine ⟨σ, hs, fun μ hμ => ?_⟩
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    using Real.abs_le_sqrt (bound _ (hμ.pow 2))

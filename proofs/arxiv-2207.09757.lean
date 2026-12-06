import OMAStatements.S_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have h2 := h 0 2 (by norm_num) 1 (by norm_num)
  simp [OMA.S_arxiv_2207_09757.L, Finset.prod_range_succ, Nat.choose] at h2
  norm_num at h2

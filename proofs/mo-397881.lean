import OMAStatements.S_mo_397881

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hscale
  rw [convex_iff_add_mem]
  constructor
  · intro hconv x hx y hy
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
      hconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have hdouble : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simpa only [smul_add, smul_smul, hdouble, one_smul] using
      hscale 2 (by norm_num) _ hmid
  · intro hadd x hx y hy a b ha hb _
    exact hadd _ (hscale a ha x hx) _ (hscale b hb y hy)

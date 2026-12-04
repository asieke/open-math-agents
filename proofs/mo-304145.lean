import OMAStatements.S_mo_304145

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  have hfrac (c x : ℝ) : OMA.S_mo_304145.fracConst c s x = 0 := by
    have hcancel : 2 * c - c - c = 0 := by ring
    simp [OMA.S_mo_304145.fracConst, hcancel]
  have hnotMem (c : ℝ) (hc : c ≠ 0) :
      ¬ MemLp (fun _ : ℝ => c) 2 volume := by
    rw [memLp_const_iff (by norm_num) (by norm_num), Real.volume_univ]
    simp [hc]
  refine ⟨hnotMem 1 (by norm_num), hnotMem 2 (by norm_num), ?_⟩
  simp [hfrac]

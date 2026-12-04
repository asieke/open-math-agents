import OMAStatements.S_arxiv_2411_12652

open OMA.S_arxiv_2411_12652

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hw
  constructor
  · simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw]
    omega
  · intro i _
    have attached := (C i).attached
    unfold Component.excess Component.genus
    by_cases h : (C i).loops = 0 ∧ (C i).epsilon = 0
    · obtain ⟨hl, he⟩ := h
      have treeLegs := (C i).treeLegs hl
      by_cases hnum : (C i).numbered = 0
      · have noOmegaEdge := (C i).noOmegaEdge hl he hnum
        omega
      · omega
    · omega

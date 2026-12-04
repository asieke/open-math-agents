import OMAStatements.S_arxiv_2604_27615

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hopen : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hprod : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact Set.disjoint_left.mp (h t ht) ⟨y, hy, rfl⟩
  obtain ⟨U, V, _, hV, hJU, hAV, hUV⟩ := generalized_tube_lemma hJ hA hopen hprod
  obtain ⟨δ, hδ, hthick⟩ := hA.exists_thickening_subset_open hV hAV
  refine ⟨δ, hδ, ?_⟩
  intro A' _ hdist t ht
  apply Set.disjoint_left.mpr
  rintro z ⟨y, hy, rfl⟩
  have hythick : y ∈ Metric.thickening δ A := by
    change Metric.infEDist y A < ENNReal.ofReal δ
    exact (Metric.infEDist_le_hausdorffEDist_of_mem hy).trans_lt hdist
  exact hUV (show (t, y) ∈ U ×ˢ V from ⟨hJU ht, hthick hythick⟩)

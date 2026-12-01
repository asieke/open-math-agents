import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

/-! The finite Ramsey property for triples is monotone in the number of vertices. -/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm f
  let e := Fin.castLEEmb hmn
  obtain ⟨S, hS, b, hb⟩ := hm (fun t => f (t.map e))
  refine ⟨S.map e, (Finset.card_map e).trans hS, b, ?_⟩
  intro t ht hcard
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
  exact hb u hu (by simpa only [Finset.card_map] using hcard)

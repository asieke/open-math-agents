import OMAStatements.S_mo_64058

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  have extensions (i : I) : ∃ U : Finset V, S i ⊆ U ∧ U ⊆ B i ∧ U.card = k i := by
    obtain ⟨hSB, hSk, hkB⟩ := h i
    exact Finset.exists_subsuperset_card_eq hSB hSk hkB
  choose T hST hTB hcard using extensions
  refine ⟨T, fun i => ⟨hST i, hTB i, hcard i⟩, Submodule.span_mono ?_⟩
  exact Set.iUnion_mono fun i => Finset.coe_subset.mpr (hST i)

import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b _ hf hfa
  constructor
  · intro hne t ht
    by_contra! hft
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have hz : 0 ∈ f '' Set.Icc a t :=
      intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hft, hfa.le⟩
    obtain ⟨x, hx, hfx⟩ := hz
    exact hne x (hsub hx) hfx
  · intro hpos t ht
    exact (hpos t ht).ne'

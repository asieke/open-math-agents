import OMAStatements.S_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    apply Finite.injective_iff_bijective.mp
    intro a b hab
    exact Finset.card_le_one.mp (h (f b)) a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩) b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)
  · intro hf y
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact hf.1 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

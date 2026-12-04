import OMAStatements.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    simp only [OMA.S_mo_391426.enumerate, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSubset, hCard⟩, hLeft, hRight⟩
      exact ⟨hSubset, hCard, Finset.card_image_iff.mp (hLeft.trans hCard.symm),
        Finset.card_image_iff.mp (hRight.trans hCard.symm)⟩
    · rintro ⟨hSubset, hCard, hLeft, hRight⟩
      exact ⟨⟨hSubset, hCard⟩, (Finset.card_image_iff.mpr hLeft).trans hCard,
        (Finset.card_image_iff.mpr hRight).trans hCard⟩
  · have hEdges : E.card ≤ n * n := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using E.card_le_univ
    calc
      (E.powersetCard k).card = E.card.choose k := Finset.card_powersetCard k E
      _ ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n * n) ^ k := Nat.pow_le_pow_left hEdges k
      _ = n ^ (2 * k) := by rw [pow_mul, pow_two]

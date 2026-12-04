import OMAStatements.S_mo_441060

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hit_eq (U : Set X) : OMA.S_mo_441060.hit R U =
      (Quotient.mk R) ⁻¹' ((Quotient.mk R) '' U) := by
    ext x
    change (∃ u ∈ U, R.r x u) ↔ (∃ u ∈ U, Quotient.mk R u = Quotient.mk R x)
    exact ⟨fun ⟨u, hu, hxu⟩ => ⟨u, hu, (Quotient.sound hxu).symm⟩,
      fun ⟨u, hu, hux⟩ => ⟨u, hu, Quotient.exact hux.symm⟩⟩
  have quotientMap : IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  have closed_iff : (∀ C : Set X, IsClosed C → IsClosed (OMA.S_mo_441060.hit R C)) ↔
      IsClosedMap (Quotient.mk R) := by
    simp only [hit_eq, quotientMap.isCoinducing.isClosed_preimage, IsClosedMap]
  refine ⟨?_, closed_iff, ?_⟩
  · simp only [hit_eq, quotientMap.isCoinducing.isOpen_preimage, IsOpenMap]
  · intro _ hClosed
    refine ⟨fun q => ?_⟩
    obtain ⟨x, rfl⟩ := quotientMap.surjective q
    simpa only [image_singleton] using (closed_iff.mp hClosed) {x} isClosed_singleton

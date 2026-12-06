import OMAStatements.S_mo_67489

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y hsurj hinj
  have hcont : Continuous (OMA.S_mo_67489.shrinkMap H Y) :=
    Continuous.quotient_map' continuous_subtype_val _
  have hbij : Function.Bijective (OMA.S_mo_67489.shrinkMap H Y) := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn' with | h y => ?_
      induction b using Quotient.inductionOn' with | h z => ?_
      have h1 : (y : X) ∈ MulAction.orbit G (z : X) := by
        have := Quotient.exact' hab
        exact this
      exact Quotient.sound' (hinj y z h1)
    · intro q
      induction q using Quotient.inductionOn' with | h x => ?_
      obtain ⟨y, hy⟩ := hsurj x
      refine ⟨Quotient.mk (MulAction.orbitRel H Y) y, ?_⟩
      exact (Quotient.sound ((MulAction.orbitRel_apply).2 hy)).symm
  refine ⟨hcont, hbij, ?_⟩
  rintro (hY | ⟨hY, hT2⟩)
  · refine ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcont ?_, rfl⟩
    intro U hU
    let V : Set Y := Quotient.mk (MulAction.orbitRel H Y) ⁻¹' U
    have hV : IsOpen V := hU
    have hVX : IsOpen (Subtype.val '' V : Set X) := hY.isOpenMap_subtype_val V hV
    have himg : (Equiv.ofBijective _ hbij) '' U
        = Quotient.mk (MulAction.orbitRel G X) '' (Subtype.val '' V) := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        induction u using Quotient.inductionOn' with | h y => ?_
        exact ⟨y, ⟨y, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨Quotient.mk (MulAction.orbitRel H Y) y, hy, rfl⟩
    rw [himg]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hVX
  · have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
    exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), rfl⟩

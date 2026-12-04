import OMAStatements.S_arxiv_2502_03310

open OMA.S_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let descend : G ⧸ H → G ⧸ H :=
    Quotient.map' σ (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa only [map_mul, map_inv] using hH (a⁻¹ * b) hab)
  let includeFixed : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
    Quotient.map' (fixedSubgroup σ).subtype (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have descend_mk (g : G) : descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl
  have includeFixed_mk (f : fixedSubgroup σ) :
      includeFixed (QuotientGroup.mk f) = QuotientGroup.mk (f : G) := rfl
  have fixed_mk_iff (g : G) :
      (QuotientGroup.mk g : G ⧸ H) ∈ {q | descend q = q} ↔ coboundary σ g ∈ H := by
    change (descend (QuotientGroup.mk g) = QuotientGroup.mk g) ↔ _
    rw [descend_mk, eq_comm, QuotientGroup.eq]
    rfl
  have coboundary_eq_iff (g h : G) :
      coboundary σ g = coboundary σ h ↔ σ (g * h⁻¹) = g * h⁻¹ := by
    change (g⁻¹ * σ g = h⁻¹ * σ h) ↔ _
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]
  refine ⟨descend, includeFixed, descend_mk, ?_, includeFixed_mk, ?_, ?_⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [descend_mk, descend_mk, hσ g]
  · intro q r hqr
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective r
    rw [includeFixed_mk, includeFixed_mk, QuotientGroup.eq] at hqr
    exact QuotientGroup.eq.mpr hqr
  · constructor
    · intro hRange
      apply Set.Subset.antisymm
      · rintro _ ⟨h, hh, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), ⟨h, rfl⟩⟩
      · rintro _ ⟨hdH, g, rfl⟩
        have hq := (fixed_mk_iff g).mpr hdH
        rw [← hRange] at hq
        obtain ⟨q, hq⟩ := hq
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
        rw [includeFixed_mk, QuotientGroup.eq] at hq
        refine ⟨(f : G)⁻¹ * g, hq, ?_⟩
        have hf : σ (f : G) = (f : G) := f.property
        symm
        apply (coboundary_eq_iff _ _).mpr
        simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hf
    · intro hCoboundary
      apply Set.Subset.antisymm
      · rintro _ ⟨q, rfl⟩
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
        change descend (includeFixed (QuotientGroup.mk f)) = includeFixed (QuotientGroup.mk f)
        have hf : σ (f : G) = (f : G) := f.property
        rw [includeFixed_mk, descend_mk, hf]
      · intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hdH := (fixed_mk_iff g).mp hq
        have hd : coboundary σ g ∈ coboundary σ '' (H : Set G) := by
          rw [hCoboundary]
          exact ⟨hdH, ⟨g, rfl⟩⟩
        obtain ⟨h, hh, heq⟩ := hd
        have hf := (coboundary_eq_iff g h).mp heq.symm
        refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hf⟩, ?_⟩
        rw [includeFixed_mk]
        exact QuotientGroup.mk_mul_of_mem g (H.inv_mem hh)

import OMAStatements.S_mo_242374

lemma OMA.aux_split {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (d : V →ₗ[ℝ] W) (hd : Function.Surjective d) (P : Submodule ℝ V) :
    IsCompl (LinearMap.ker d) P ↔ ∃! s : W →ₗ[ℝ] V, d.comp s = LinearMap.id ∧ LinearMap.range s = P := by
  constructor
  · intro h
    have hinj : Function.Injective (d.domRestrict P) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx' : (x : V) ∈ LinearMap.ker d := by simpa using hx
      have : (x : V) ∈ LinearMap.ker d ⊓ P := ⟨hx', x.2⟩
      rw [h.inf_eq_bot] at this
      exact Subtype.ext (by simpa using this)
    have hsurj : Function.Surjective (d.domRestrict P) := by
      intro w
      obtain ⟨v, rfl⟩ := hd w
      have hv : v ∈ LinearMap.ker d ⊔ P := by rw [h.sup_eq_top]; trivial
      obtain ⟨k, hk, p, hp, rfl⟩ := Submodule.mem_sup.1 hv
      refine ⟨⟨p, hp⟩, ?_⟩
      have : d k = 0 := hk
      simp [this]
    let e := LinearEquiv.ofBijective (d.domRestrict P) ⟨hinj, hsurj⟩
    have he : ∀ w, d (e.symm w : V) = w := by
      intro w
      exact e.apply_symm_apply w
    refine ⟨P.subtype.comp e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · ext w; simp [he]
    · apply le_antisymm
      · rintro _ ⟨w, rfl⟩; exact (e.symm w).2
      · intro x hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        simp
    · rintro s ⟨hs1, hs2⟩
      ext w
      have h2 : s w ∈ P := hs2 ▸ ⟨w, rfl⟩
      have h3 : (P.subtype.comp e.symm.toLinearMap) w ∈ P := (e.symm w).2
      have h4 : d ((P.subtype.comp e.symm.toLinearMap) w) = w := he w
      have h5 : s w - (P.subtype.comp e.symm.toLinearMap) w ∈ LinearMap.ker d ⊓ P := by
        refine ⟨?_, P.sub_mem h2 h3⟩
        have := congrArg (fun f => f w) hs1
        have h6 : d (s w) = w := by simpa using this
        show d (s w - (P.subtype.comp e.symm.toLinearMap) w) = 0
        rw [map_sub, h6, h4, sub_self]
      rw [h.inf_eq_bot] at h5
      have : s w - (P.subtype.comp e.symm.toLinearMap) w = 0 := by simpa using h5
      exact sub_eq_zero.1 this
  · rintro ⟨s, ⟨hs1, hs2⟩, _⟩
    have hs : ∀ w, d (s w) = w := fun w => by
      have := congrArg (fun f => f w) hs1
      simpa using this
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      rw [← hs2] at hx2
      obtain ⟨w, rfl⟩ := hx2
      have : d (s w) = 0 := hx1
      rw [hs] at this
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have h1 : v - s (d v) ∈ LinearMap.ker d := by simp [LinearMap.mem_ker, hs]
      have h2 : s (d v) ∈ P := hs2 ▸ ⟨d v, rfl⟩
      have := Submodule.add_mem_sup h1 h2
      simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intro E F _ _ _ _ _ _ H K _ _ I J G M _ _ _ _ _ _ _ _ _ p _ d hd P
  exact OMA.aux_split d hd P

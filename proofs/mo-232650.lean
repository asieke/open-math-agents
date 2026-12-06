import OMAStatements.S_mo_232650

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have key : ∀ u : Set (ℂ × ℂ), u ∈ nhds ((0:ℂ), (0:ℂ)) → ∃ y : ℂ, y ≠ 0 ∧ ((0:ℂ), y) ∈ u := by
    intro u hu
    have hc : Continuous (fun y : ℂ => ((0:ℂ), y)) := by fun_prop
    have h1 : (fun y : ℂ => ((0:ℂ), y)) ⁻¹' u ∈ nhds (0:ℂ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hu)
    have h2 : ∀ᶠ y in nhdsWithin (0:ℂ) {0}ᶜ, ((0:ℂ), y) ∈ u :=
      mem_nhdsWithin_of_mem_nhds h1
    obtain ⟨y, hy, hy0⟩ := (h2.and eventually_mem_nhdsWithin).exists
    exact ⟨y, hy0, hy⟩
  constructor
  · rintro ⟨U, Z, hU, hZ, hSUZ⟩
    have hSZ : OMA.S_mo_232650.S ⊆ Z := by
      rw [hSUZ]; exact Set.inter_subset_right
    have hZuniv : Z = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      have : p ∈ closure {q : ℂ × ℂ | q.1 ≠ 0} := by
        have hd : Dense {q : ℂ × ℂ | q.1 ≠ 0} := by
          have : {q : ℂ × ℂ | q.1 ≠ 0} = (Prod.fst ⁻¹' {0}ᶜ) := rfl
          rw [this]
          exact (dense_compl_singleton (0:ℂ)).preimage isOpenMap_fst
        exact hd p
      exact (closure_minimal (fun q hq => hSZ (Or.inl hq)) hZ) this
    rw [hZuniv, Set.inter_univ] at hSUZ
    have hopen : IsOpen OMA.S_mo_232650.S := hSUZ ▸ hU
    have hmem : OMA.S_mo_232650.S ∈ nhds ((0:ℂ), (0:ℂ)) :=
      hopen.mem_nhds (Or.inr rfl)
    obtain ⟨y, hy, hyS⟩ := key _ hmem
    rcases hyS with h | h
    · exact h rfl
    · exact hy h
  · intro hl
    have := hl
    let x0 : OMA.S_mo_232650.S := ⟨((0:ℂ), (0:ℂ)), Or.inr rfl⟩
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds x0
    obtain ⟨u, hu, huK⟩ := (mem_nhds_subtype _ _ _).1 hKn
    have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
    obtain ⟨u', hu'u, hu'o, hu'0⟩ := mem_nhds_iff.1 hu
    obtain ⟨y, hy, hyu⟩ := key u' (hu'o.mem_nhds hu'0)
    have hc : Continuous (fun x : ℂ => (x, y)) := by fun_prop
    have ht : Filter.Tendsto (fun x : ℂ => (x, y)) (nhdsWithin (0:ℂ) {0}ᶜ) (nhds ((0:ℂ), y)) :=
      (hc.tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in nhdsWithin (0:ℂ) {0}ᶜ, (x, y) ∈ Subtype.val '' K := by
      have h1 : (fun x : ℂ => (x, y)) ⁻¹' u' ∈ nhds (0:ℂ) :=
        hc.continuousAt.preimage_mem_nhds (hu'o.mem_nhds hyu)
      have h2 : ∀ᶠ x in nhdsWithin (0:ℂ) {0}ᶜ, (x, y) ∈ u' :=
        mem_nhdsWithin_of_mem_nhds h1
      have h2 := h2.and eventually_mem_nhdsWithin
      filter_upwards [h2] with x hx
      exact ⟨⟨(x, y), Or.inl hx.2⟩, huK (hu'u hx.1), rfl⟩
    have hmem : ((0:ℂ), y) ∈ Subtype.val '' K :=
      hK'.mem_of_tendsto ht hev
    obtain ⟨⟨p, hp⟩, _, hpe⟩ := hmem
    have : p = ((0:ℂ), y) := hpe
    subst this
    rcases hp with h | h
    · exact h rfl
    · exact hy h

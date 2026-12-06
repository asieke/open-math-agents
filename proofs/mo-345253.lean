import OMAStatements.S_mo_345253

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote hs
  let g : Set ℕ → Set ℕ := fun S => {x | x ∈ S ∧ x ∉ (denote x).1 {x}}
  have hg : ScottContinuous g := by
    intro d hd hdir a ha
    have hmono : Monotone g := fun S T h x hx => ⟨h hx.1, hx.2⟩
    constructor
    · rintro _ ⟨s, hs', rfl⟩
      exact hmono (ha.1 hs')
    · intro b hb x hx
      have h1 : a ⊆ ⋃₀ d := ha.2 (fun s hs => Set.subset_sUnion_of_mem hs)
      obtain ⟨s, hsd, hxs⟩ := h1 hx.1
      exact hb ⟨s, hsd, rfl⟩ ⟨hxs, hx.2⟩
  obtain ⟨n, hn⟩ := hs ⟨g, hg⟩
  have h1 : g {n} = (denote n).1 {n} := by rw [hn]
  by_cases h : n ∈ (denote n).1 {n}
  · have : n ∈ g {n} := by rw [h1]; exact h
    exact this.2 h
  · have : n ∈ g {n} := ⟨rfl, h⟩
    rw [h1] at this
    exact h this

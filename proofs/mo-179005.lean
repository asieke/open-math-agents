import OMAStatements.S_mo_179005

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hA
  let L : Set (G × H) := (fun g : G => (g,(1:H))) '' A.letters ∪ (fun h : H => ((1:G),h)) '' B.letters
  have hfst : ∀ t ∈ L, t.1 ∈ A.letters := by
    rintro t (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ha
    · exact A.unit
  let P : OMA.S_mo_179005.Alphabet (G × H) :=
    { letters := L
      finite := (A.finite.image _).union (B.finite.image _)
      unit := Or.inl ⟨1, A.unit, rfl⟩
      inverse := by
        rintro t (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨a⁻¹, A.inverse a ha, by simp⟩
        · exact Or.inr ⟨b⁻¹, B.inverse b hb, by simp⟩
      generates := by
        rintro ⟨g, h⟩
        obtain ⟨wa, hwa, hpa⟩ := A.generates g
        obtain ⟨wb, hwb, hpb⟩ := B.generates h
        refine ⟨wa.map (MonoidHom.inl G H) ++ wb.map (MonoidHom.inr G H), ?_, ?_⟩
        · intro t ht
          rcases List.mem_append.1 ht with ht | ht
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
            exact Or.inl ⟨a, hwa a ha, rfl⟩
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
            exact Or.inr ⟨b, hwb b hb, rfl⟩
        · rw [List.prod_append, ← map_list_prod, ← map_list_prod, hpa, hpb]
          ext <;> simp }
  refine ⟨P, rfl, ?_⟩
  rintro ⟨f, C, hC, hf⟩
  apply hA
  have key : ∀ x y : G, OMA.S_mo_179005.wd L (x, 1) (y, 1) = OMA.S_mo_179005.wd A.letters x y := by
    intro x y
    unfold OMA.S_mo_179005.wd
    congr 1
    ext n
    constructor
    · rintro ⟨w, hw, hp, hl⟩
      refine ⟨w.map Prod.fst, ?_, ?_, by simpa using hl⟩
      · intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact hfst t (hw t ht)
      · have := congrArg Prod.fst hp
        rw [show (x, (1:H))⁻¹ * (y, 1) = (x⁻¹ * y, (1:H)) by ext <;> simp] at this
        have h2 := map_list_prod (MonoidHom.fst G H) w
        simp only [MonoidHom.coe_fst] at h2
        rw [← h2]
        exact this
    · rintro ⟨w, hw, hp, hl⟩
      refine ⟨w.map (MonoidHom.inl G H), ?_, ?_, by simpa using hl⟩
      · intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact Or.inl ⟨t, hw t ht, rfl⟩
      · rw [← map_list_prod, hp]
        ext <;> simp
  refine ⟨fun x => f (x, 1), C, hC, fun x y => ?_⟩
  have := hf (x, 1) (y, 1)
  rw [show P.letters = L from rfl, key] at this
  exact this

import OMAStatements.S_mo_349745

open CategoryTheory OMA.S_mo_349745
theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨?_, ?_⟩
  · refine ⟨Quotient r, inferInstance, Paths.of V ⋙q (Quotient.functor r).toPrefunctor, ?_, ?_⟩
    · intro x y a b h
      have e : Quotient.functor r = Paths.lift (Paths.of V ⋙q (Quotient.functor r).toPrefunctor) :=
        Paths.lift_unique _ _ rfl
      rw [← e]
      exact CategoryTheory.Quotient.sound r h
    · intro D _ p hp
      have H : ∀ (x y : Paths V) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
          (Paths.lift p).map f₁ = (Paths.lift p).map f₂ := hp
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) H, ?_, ?_⟩
      · show Paths.of V ⋙q (Quotient.functor r ⋙ CategoryTheory.Quotient.lift r (Paths.lift p) H).toPrefunctor = p
        rw [CategoryTheory.Quotient.lift_spec]
        exact Paths.lift_spec p
      · intro F' hF'
        apply CategoryTheory.Quotient.lift_unique r (Paths.lift p) H F'
        exact Paths.lift_unique p _ hF'
  · intro C D _ _ i j hi hj
    obtain ⟨F, hF, hFu⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, hGu⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · obtain ⟨K, _, hK⟩ := hi.2 C i hi.1
      have h1 := hK (F ⋙ G) (by
        show i ⋙q (F.toPrefunctor ⋙q G.toPrefunctor) = i
        rw [← Prefunctor.comp_assoc, hF, hG])
      have h2 := hK (𝟭 C) rfl
      rw [h1, h2]
    · obtain ⟨K, _, hK⟩ := hj.2 D j hj.1
      have h1 := hK (G ⋙ F) (by
        show j ⋙q (G.toPrefunctor ⋙q F.toPrefunctor) = j
        rw [← Prefunctor.comp_assoc, hG, hF])
      have h2 := hK (𝟭 D) rfl
      rw [h1, h2]

import OMAStatements.S_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨hgf, hfg⟩
    let e : V ≃ₗ[K] V :=
      { f with
        invFun := g
        left_inv := hgf
        right_inv := hfg }
    refine ⟨e, LinearEquiv.refl K V, ?_, ?_⟩
    · intro x
      rfl
    · intro x
      exact hfg x
  · rintro ⟨e₀, e₁, hf, hg⟩
    constructor
    · intro x
      apply e₀.injective
      exact (hg (f x)).trans (hf x)
    · intro x
      apply e₁.injective
      exact (hf (g x)).trans (hg x)

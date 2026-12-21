import OMAStatements.S_mo_61062

theorem OMA.solution : type_of% @OMA.S_mo_61062.main := by
  intro K L F _ _ _ _ _ _ _
  refine ⟨fun σ p => Subsingleton.elim _ _, ?_, ?_⟩
  · intro σ φ h
    ext x
    have := congrArg (fun f : L →ₐ[K] F => f x) h
    exact φ.toRingHom.injective this
  · intro φ₁ φ₂
    have hinj : Function.Injective (fun σ : L ≃ₐ[K] L => φ₁.comp σ.toAlgHom) := by
      intro σ τ h
      ext x
      have := congrArg (fun f : L →ₐ[K] F => f x) h
      exact φ₁.toRingHom.injective this
    have hc : Nat.card (L →ₐ[K] F) ≤ Nat.card (L ≃ₐ[K] L) := by
      rw [IsGalois.card_aut_eq_finrank]
      exact card_algHom_le_finrank K L F
    obtain ⟨σ, hσ⟩ := (hinj.bijective_of_nat_card_le hc).2 φ₂
    exact ⟨σ, hσ⟩


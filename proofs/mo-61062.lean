import Mathlib

namespace OMA.S_mo_61062

/-- For a finite Galois extension `L / K`, the Galois group `L ≃ₐ[K] L` acts trivially on the
underlying topological space `PrimeSpectrum L`, yet acts freely and transitively on the `F`-points
`L →ₐ[K] F` (i.e., `Spec F → Spec L` over `Spec K`) for any field `F` over `K` admitting a
`K`-algebra embedding of `L` (MathOverflow 61062). -/
theorem main :
    ∀ (K L F : Type*) [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
      [FiniteDimensional K L] [IsGalois K L],
      (∀ (σ : L ≃ₐ[K] L) (p : PrimeSpectrum L), PrimeSpectrum.comap σ.toRingHom p = p) ∧
      (∀ (σ : L ≃ₐ[K] L) (φ : L →ₐ[K] F), φ.comp σ.toAlgHom = φ → σ = 1) ∧
      (∀ (φ₁ φ₂ : L →ₐ[K] F), ∃ σ : L ≃ₐ[K] L, φ₁.comp σ.toAlgHom = φ₂) := by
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

end OMA.S_mo_61062

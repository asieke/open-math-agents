import OMAStatements.S_mo_395553
import Mathlib

open OMA.S_mo_395553 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J eI eJ
    constructor
    · intro h
      have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
      let φ : (Fin d → R) →ₗ[R] (Fin d → R) :=
        eJ.toLinearMap ∘ₗ (Ideal.Quotient.factorₐ R hIJ).toLinearMap ∘ₗ eI.symm.toLinearMap
      have hsurj : Function.Surjective φ := by
        intro y
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eJ.symm y)
        refine ⟨eI (Ideal.Quotient.mk I x), ?_⟩
        simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.factorₐ_apply_mk]
        rw [hx, LinearEquiv.apply_symm_apply]
      have hinj := OrzechProperty.injective_of_surjective_endomorphism φ hsurj
      refine le_antisymm hIJ fun x hx => ?_
      have h0 : φ (eI (Ideal.Quotient.mk I x)) = φ 0 := by
        simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.factorₐ_apply_mk, map_zero]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have := hinj h0
      rw [LinearEquiv.map_eq_zero_iff] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    · rintro rfl x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro A _ g f hg
    refine ⟨fun x y => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc⟩
      refine ⟨c, hg _ _ ?_⟩
      rw [mul_sub, hc, mul_assoc]
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← mul_sub, hc, mul_assoc]
    · rintro ⟨w, rfl⟩
      exact ⟨w, by simp⟩
    · rintro ⟨x, c, hc⟩
      refine ⟨x + f * c, ?_⟩
      rw [mul_add, ← mul_assoc, ← hc]
      ring
  · intro B _ r hr
    have key : ∀ roots : Fin d → B, pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d - r), ∏ i ∈ t, roots i := by
      intro roots
      unfold pushClass
      rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hr)]
      simp
    exact ⟨key, fun l diag => key _⟩

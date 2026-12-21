import OMAStatements.S_mo_40936
import Mathlib

namespace OMA.P_mo_40936

open Polynomial

theorem main_proof :
    let I3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
    let I2 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}
    let hle : I3 ≤ I2 := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Polynomial.X, by ring⟩
    let f : (Polynomial ℤ ⧸ I3) →+* (Polynomial ℤ ⧸ I2) := Ideal.Quotient.factor hle
    letI : Algebra (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) := f.toAlgebra
    Function.Surjective f ∧
    Nonempty (TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) ≃+*
      (Polynomial ℤ ⧸ I2)) ∧
    IsEmpty (TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) ≃+* ℤ) := by
  intro I3 I2 hle f
  letI : Algebra (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) := f.toAlgebra
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have hsurj' : Function.Surjective (algebraMap (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2)) := hsurj
  have hbij : Function.Bijective
      (Algebra.TensorProduct.includeRight :
        (Polynomial ℤ ⧸ I2) →ₐ[Polynomial ℤ ⧸ I3]
          TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2)) := by
    refine ⟨?_, Algebra.TensorProduct.includeRight_surjective _ hsurj'⟩
    intro a b hab
    have := congrArg (Algebra.TensorProduct.lmul' (Polynomial ℤ ⧸ I3)
      (S := Polynomial ℤ ⧸ I2)) hab
    simpa [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lmul'_apply_tmul]
      using this
  let E := (RingEquiv.ofBijective _ hbij).symm
  refine ⟨hsurj, ⟨E⟩, ⟨fun e => ?_⟩⟩
  let φ : (Polynomial ℤ ⧸ I2) ≃+* ℤ := E.symm.trans e
  have hX2 : (Ideal.Quotient.mk I2 X) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have h0 : φ (Ideal.Quotient.mk I2 X) = 0 := by
    have : φ (Ideal.Quotient.mk I2 X) ^ 2 = 0 := by rw [← map_pow, hX2, map_zero]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hX0 : Ideal.Quotient.mk I2 X = 0 := φ.injective (by rw [h0, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hX0
  have := hX0 1 (by norm_num)
  simp at this

end OMA.P_mo_40936

theorem OMA.solution : type_of% @OMA.S_mo_40936.main := OMA.P_mo_40936.main_proof

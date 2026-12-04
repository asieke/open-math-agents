import OMAStatements.S_mo_200752

open TensorProduct
open scoped TensorProduct BigOperators

namespace OMA.Mo200752

theorem coevaluation_eq_basis_sum {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] {ι : Type} [Fintype ι] (b : Module.Basis ι K U) :
    coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
  classical
  let e : (U ⊗[K] Module.Dual K U) ≃ₗ[K] (U →ₗ[K] U) :=
    (TensorProduct.comm K U (Module.Dual K U)).trans (dualTensorHomEquivOfBasis b)
  have basis_sum (κ : Type) [Fintype κ] (c : Module.Basis κ K U) :
      e (∑ i, c i ⊗ₜ[K] c.coord i) = LinearMap.id := by
    apply LinearMap.ext
    intro u
    simpa only [map_sum, e, LinearEquiv.trans_apply, comm_tmul, dualTensorHomEquivOfBasis_apply,
      LinearMap.sum_apply, dualTensorHom_apply, LinearMap.id_apply, Module.Basis.coord_apply]
      using c.sum_repr u
  apply e.injective
  rw [coevaluation_apply_one]
  exact (basis_sum _ (Module.Basis.ofVectorSpace K U)).trans (basis_sum _ b).symm

theorem contractRight_assoc_tmul {K Y U : Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    (z : Y ⊗[K] U) (φ : Module.Dual K U) :
    TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U) (z ⊗ₜ[K] φ)) =
      TensorProduct.map LinearMap.id φ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul y u => simp only [assoc_tmul, map_tmul, contractRight_apply]
  | add z w hz hw => simp only [add_tmul, map_add, hz, hw]

end OMA.Mo200752

theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [OMA.Mo200752.coevaluation_eq_basis_sum b]
  simp only [tmul_sum, map_sum, assoc_symm_tmul, map_tmul, LinearMap.id_apply,
    OMA.Mo200752.contractRight_assoc_tmul]

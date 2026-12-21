import OMAStatements.S_mo_361249
import Mathlib

namespace OMA.P_mo_361249

open scoped InnerProductSpace

theorem main_proof :
    ∀ (G : Type) [Group G] [Fintype G],
      ∃ (L R : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G)),
        (∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (L g f) x = f (g⁻¹ * x)) ∧
        (∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (R g f) x = f (x * g)) ∧
        (∀ (g : G) (f₁ f₂ : EuclideanSpace ℂ G),
          ⟪L g f₁, L g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ ∧ ⟪R g f₁, R g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ) ∧
        (∀ (g h : G) (f : EuclideanSpace ℂ G), L g (R h f) = R h (L g f)) := by
  intro G _ _
  let L : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) :=
    { toFun := fun g => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)
      map_one' := by
        ext f x
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_symm, Equiv.Perm.coe_one]
      map_mul' := by
        intro a b
        ext f x
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, mul_assoc] }
  let R : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) :=
    { toFun := fun g => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g⁻¹)
      map_one' := by
        ext f x
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_symm, Equiv.Perm.coe_one]
      map_mul' := by
        intro a b
        ext f x
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, mul_assoc] }
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩
  · intro g f x
    simp [L, LinearIsometryEquiv.piLpCongrLeft_apply]
  · intro g f x
    simp [R, LinearIsometryEquiv.piLpCongrLeft_apply]
  · intro g f₁ f₂
    exact ⟨(L g).inner_map_map f₁ f₂, (R g).inner_map_map f₁ f₂⟩
  · intro g h f
    ext x
    simp [L, R, LinearIsometryEquiv.piLpCongrLeft_apply, mul_assoc]

end OMA.P_mo_361249

theorem OMA.solution : type_of% @OMA.S_mo_361249.main := OMA.P_mo_361249.main_proof

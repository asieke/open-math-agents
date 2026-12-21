import OMAStatements.S_mo_487281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487281.main := by
  intro n α β hα hβ
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hfun : ((α * β).symm : (Fin n → ℝ) → (Fin n → ℝ)) = β.symm ∘ α.symm := by
      ext y; simp [Equiv.Perm.mul_def]
    rw [hfun, fderiv_comp x (hβ _) (hα x)]
    have := LinearMap.det_comp ((fderiv ℝ (⇑β.symm) (α.symm x)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      ((fderiv ℝ (⇑α.symm) x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    rw [mul_comm]
    exact this
  · have hfun : ((1 : Equiv.Perm (Fin n → ℝ)).symm : (Fin n → ℝ) → (Fin n → ℝ)) = id := by
      ext y; rfl
    rw [hfun, fderiv_id]
    simp

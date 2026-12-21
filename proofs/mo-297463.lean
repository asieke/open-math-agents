import OMAStatements.S_mo_297463
import Mathlib

open OMA.S_mo_297463 in
theorem OMA.solution : type_of% @OMA.S_mo_297463.main := by
  intro G Ghat _ _ _ _ _ _ f hf
  refine ⟨fun H hH => ?_, fun K hK => ?_, fun H K hK => ?_⟩
  · apply SetLike.coe_injective
    show f ⁻¹' closure (f '' (H : Set G)) = H
    rw [← hf.closure_eq_preimage_closure_image, hH.closure_eq]
  · apply Subgroup.topologicalClosure_minimal _ _ hK
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  · constructor
    · intro h x hx
      exact h (Subgroup.le_topologicalClosure _ ⟨x, hx, rfl⟩)
    · intro h
      apply Subgroup.topologicalClosure_minimal _ _ hK
      rintro _ ⟨x, hx, rfl⟩
      exact h hx

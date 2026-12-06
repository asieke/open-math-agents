import OMAStatements.S_mo_482125
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  have key : ∀ θ : ℝ, 0 ≤ θ → HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-(1 + θ)⁻¹ ^ 2) θ := by
    intro θ hθ
    have hne : (1 + θ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 θ := by
      simpa using HasDerivAt.const_add (1:ℝ) (hasDerivAt_id θ)
    have := HasDerivAt.inv h1 hne
    refine HasDerivAt.congr_deriv this ?_
    field_simp
  refine h 1 one_pos ⟨fun x => (1 + x)⁻¹, ?_, ?_, ?_⟩
  · intro θ hθ
    have hne : (1 + θ) ≠ 0 := by positivity
    refine ⟨(key θ hθ).differentiableAt, ?_⟩
    rw [(key θ hθ).deriv]
    field_simp
    ring
  · simp
  · rw [(key 0 le_rfl).deriv]; simp

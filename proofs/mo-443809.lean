import OMAStatements.S_mo_443809
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 (Matrix.diagonal ![1, -1]) (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simp [Fin.prod_univ_two])
  have key : ∀ μ : ℂ, (μ = 1 - c ∨ μ = 1 + c) →
      μ ∈ spectrum ℂ (1 - c • (Matrix.diagonal ![(1:ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro μ hμ
    rw [spectrum.mem_iff]
    intro hu
    have hu' := (Matrix.isUnit_iff_isUnit_det _).1 hu
    have : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ
        - (1 - c • (Matrix.diagonal ![(1:ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ))
        = Matrix.diagonal ![μ - 1 + c, μ - 1 - c] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply, Matrix.algebraMap_eq_diagonal, Matrix.one_apply] <;> ring
    rw [this, Matrix.det_diagonal, Fin.prod_univ_two] at hu'
    rcases hμ with rfl | rfl <;> simp at hu'
  have h1 := hc _ (key _ (Or.inl rfl))
  have h2 := hc _ (key _ (Or.inr rfl))
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm] at h1 h2
  rw [Complex.normSq_apply] at h1 h2
  simp at h1 h2
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

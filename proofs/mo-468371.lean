import OMAStatements.S_mo_468371
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

open OMA.S_mo_468371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have h1 := (h.1 (fun p => p.1) (fun q => (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).differentiableAt))
  have h2 := congrFun h1 (0, 0)
  have e1 : ∀ q : ℂ × ℂ, V (fun p => p.1) q = q.1 * Complex.exp q.2 := by
    intro q
    have : dy (fun p : ℂ × ℂ => p.1) q = 0 := by simp [dy]
    have h3 : dx (fun p : ℂ × ℂ => p.1) q = 1 := by simp [dx]
    simp [V, this, h3]
  have e2 : ∀ q : ℂ × ℂ, U (fun p => p.1) q = Complex.exp q.2 := by
    intro q
    have h3 : dx (fun p : ℂ × ℂ => p.1) q = 1 := by simp [dx]
    simp [U, h3]
  have e1' : V (fun p : ℂ × ℂ => p.1) = fun q => q.1 * Complex.exp q.2 := funext e1
  have e2' : U (fun p : ℂ × ℂ => p.1) = fun q => Complex.exp q.2 := funext e2
  rw [e1', e2'] at h2
  have a : dx (fun q : ℂ × ℂ => q.1 * Complex.exp q.2) (0, 0) = 1 := by
    simp [dx]
  have b : dy (fun q : ℂ × ℂ => Complex.exp q.2) (0, 0) = 1 := by
    simp only [dy]
    have := (Complex.hasDerivAt_exp 0).deriv
    simpa using this
  have c : dx (fun q : ℂ × ℂ => Complex.exp q.2) (0, 0) = 0 := by
    simp [dx]
  simp only [U, V, a, b, c] at h2
  norm_num at h2

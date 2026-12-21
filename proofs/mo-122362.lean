import OMAStatements.S_mo_122362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_122362.main := by
  intro n a x f f' hx hf
  have hd : ∀ t, HasDerivAt (fun s => f (x s)) (f' (x t) (a (x t))) t := fun t =>
    (hf (x t)).comp_hasDerivAt t (hx t)
  constructor
  · intro h t
    have hc : (fun s => f (x s)) = fun _ => f (x 0) := funext h
    have h1 := hd t
    rw [hc] at h1
    exact h1.unique (hasDerivAt_const t _)
  · intro h t
    have hdiff : Differentiable ℝ (fun s => f (x s)) := fun s => (hd s).differentiableAt
    have hderiv : ∀ s, deriv (fun s => f (x s)) s = 0 := fun s => by rw [(hd s).deriv, h s]
    exact is_const_of_deriv_eq_zero hdiff hderiv t 0

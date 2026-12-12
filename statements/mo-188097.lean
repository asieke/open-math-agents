import Mathlib

/-!
# Simultaneous eigenvectors of the weighted Laplacians

Source: https://mathoverflow.net/questions/188097
Question by Hugo Chapdelaine (CC BY-SA).
Credit: @asieke

Use the simplification in remark (a) of the question. On functions independent
of the real parts the j-th Laplacian acts by -t² d²/dt² in t = yⱼ.
As the question takes the span over meromorphic functions, equations and
expansions are identities of meromorphic families. We use the local
interpretation of the differential equation. At each point the ODE holds
in a neighborhood along the coordinate line for s off a closed discrete
exceptional set. The exceptional set can depend on the point, and the
neighborhood can depend on s. In particular the usual assumption of
a common set of regular parameters suffices. Equality in the conclusion
is meromorphic for each fixed positive y, permitting cancellation at
parameters where the two exponents coincide.

The author sketches separation in remark (b) and affirms it in a comment.
Here one must also account for the meromorphic dependence of coefficients
and the possibly nonuniform exceptional sets.
-/

namespace OMA.S_mo_188097

open Filter Topology

noncomputable def root (w : ℤ) (s : ℂ) : ℂ := s - w / 2

/-- Real powers with complex exponent on the positive half-line. -/
noncomputable def power (t : ℝ) (a : ℂ) : ℂ := Complex.exp (a * Real.log t)

def EquationAt (a : ℂ) (u : ℝ → ℂ) (t : ℝ) : Prop :=
    DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
    -((t : ℂ) ^ 2) * deriv (deriv u) t = a * (1 - a) * u t

/-- A finite sum of terms of the form (3), one binary choice per index. -/
def InV {g : ℕ} (w : Fin g → ℤ) (f : (Fin g → ℝ) → ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → ℂ → ℂ) (J : ι → Finset (Fin g)),
    (∀ i, Meromorphic (A i)) ∧ ∀ y, (∀ j, 0 < y j) →
    ∀ᶠ s in codiscrete ℂ, f y s = ∑ i, A i s * ∏ j,
      power (y j) (if j ∈ J i then root (w j) s else 1 - root (w j) s)

theorem main :
    ∀ (g : ℕ), 1 ≤ g → ∀ (w : Fin g → ℤ) (f : (Fin g → ℝ) → ℂ → ℂ),
      (∀ y, (∀ j, 0 < y j) → Meromorphic (f y)) →
      (∀ (j : Fin g) y, (∀ i, 0 < y i) → ∀ᶠ s in codiscrete ℂ,
        ∀ᶠ t in 𝓝 (y j), EquationAt (root (w j) s) (fun r => f (Function.update y j r) s) t) →
      InV w f := by
  sorry

end OMA.S_mo_188097

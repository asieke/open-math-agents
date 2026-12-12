import Mathlib

/-!
# Smearing the half-wave trace and the growing exponential

Source: https://mathoverflow.net/questions/457718 (user516086)
Credit: @asieke

Work in the spectral representation. The frequencies r n are the
nonnegative square roots of the eigenvalues, repeated according to
multiplicity and indexed starting at zero. We use only the perfect
power subsequence of the classical Weyl estimate
r n = c n^(1/d) + O(1). This estimate follows by inversion of
N(R) = a R^d + O(R^(d−1)) for a closed Riemannian manifold of positive
dimension. For the counting theorem see the introduction of Canzani
and Galkowski, https://doi.org/10.1007/s00222-023-01178-5.

A diagonal operator is trace-class exactly when its entries are
absolutely summable. After testing, this holds for the half-wave
group. Its untested series diverges at every time.

For the growing exponential even boundedness fails for every nonzero
test supported in positive times, including complex and sign-changing
tests. More precisely, normalizing by exp(−a r n) gives bounded entries
exactly when the test vanishes to the right of a.
-/

namespace OMA.S_mo_457718

open Set
open scoped ContDiff

def Weyl (r : ℕ → ℝ) : Prop :=
  Monotone r ∧ (∀ n, 0 ≤ r n) ∧
  ∃ d : ℕ, 0 < d ∧ ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ n : ℕ, |r (n^d) - c*n| ≤ C

noncomputable def wave (u t : ℝ) : ℂ := Complex.exp ((↑(u*t) : ℂ) * Complex.I)

noncomputable def oscillatory (φ : ℝ → ℂ) (u : ℝ) : ℂ := ∫ t, wave u t * φ t

noncomputable def growing (φ : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t, Real.exp (u*t) • φ t

theorem main : ∀ (r : ℕ → ℝ), Weyl r → ∀ (φ : ℝ → ℂ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → Function.support φ ⊆ Ioi 0 →
    Summable (fun n => ‖oscillatory φ (r n)‖) ∧
    (∀ t, ¬ Summable fun n => wave (r n) t) ∧
    ∀ a : ℝ, BddAbove (Set.range fun n => Real.exp (-a*r n) * ‖growing φ (r n)‖) ↔
      ∀ t > a, φ t = 0 := by
  sorry

end OMA.S_mo_457718

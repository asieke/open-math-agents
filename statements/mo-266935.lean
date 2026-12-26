import Mathlib

/-!
# PT symmetry and nearest-neighbor spacings

Source: https://mathoverflow.net/questions/266935/pt-symmetry-and-the-riemann-hypothesis
Credit: @asieke

The question is why spacing laws found for particular random PT-symmetric
models need not rule out a PT-symmetric Hamiltonian on statistical grounds.
A sufficient answer is an exact realization theorem for arbitrary simple
ordered spectral laws, including the GUE spectral law in every dimension
at least two. There is no claim here about the correctness of a particular
Hamiltonian for zeta zeros, or about the distribution of those zeros.

Use the finite-dimensional parity basis with the second coordinate odd and
the others even. Time reversal is complex conjugation. A symmetric matrix H
commutes with PT precisely when P conjugate(H) = H P. We require an entire
basis of PT-fixed eigenvectors, so the symmetry is unbroken. All matrices
in the constructed ensemble are genuinely non-Hermitian almost surely.
Only the spectral law is prescribed, with no Gaussian assumption on the
entries in the new ensemble.
-/

namespace OMA.S_mo_266935

open MeasureTheory Matrix

abbrev Idx (n : ℕ) := Fin (n + 2)
abbrev Levels (n : ℕ) := Idx n → ℝ
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

noncomputable def parity (n : ℕ) : Mat n :=
  diagonal (fun i => if i = 1 then -1 else 1)

noncomputable def diag {n : ℕ} (x : Levels n) : Mat n :=
  diagonal (fun i => (x i : ℂ))

def gaps {n : ℕ} (x : Levels n) (i : Fin (n + 1)) : ℝ :=
  x i.succ - x i.castSucc

/-- A single sampling map and a single ordered spectrum reader per dimension. -/
theorem main :
    ∀ n : ℕ,
    letI : MeasurableSpace (Mat n) := borel (Mat n)
    ∃ (build : Levels n → Mat n) (read : Mat n → Levels n) (U : Mat n),
      Continuous build ∧ Continuous read ∧ IsUnit U ∧ parity n * U.map star = U ∧
      (∀ x, read (build x) = x ∧
        (build x).IsSymm ∧ parity n * (build x).map star = build x * parity n ∧
        build x * U = U * diag x ∧ (build x).charpoly = (diag x).charpoly ∧
        (StrictMono x → ¬ (build x).IsHermitian)) ∧
      ∀ μ : Measure (Levels n), IsProbabilityMeasure μ →
        (∀ᵐ x ∂μ, StrictMono x) →
        (∀ᵐ H ∂(μ.map build), StrictMono (read H) ∧ ¬ H.IsHermitian ∧
          H.IsSymm ∧ parity n * H.map star = H * parity n ∧ H * U = U * diag (read H)) ∧
        (μ.map build).map read = μ ∧
        (μ.map build).map (fun H => gaps (read H)) = μ.map gaps := by
  sorry

end OMA.S_mo_266935

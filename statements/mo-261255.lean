import Mathlib

/-!
# Can the Fourier product for subset sums approach the Cauchy–Schwarz bound?

Source: https://mathoverflow.net/questions/261255 (Will Sawin, 2017).
Formalization by @asieke using Codex, GPT-6.3 Astra.

Write k for the size of the frequency set. We ask whether, for a fixed
constant C, examples can have arbitrarily large k, relative error as small
as desired, and k = (1 - δ) log₂ N with δ arbitrarily small and positive.
Here δ may depend on the example, so rounding is unnecessary. The frequencies
are natural numbers below N. The interval has measure one, so the comparison
for the first moment is the square root of the given second-moment bound.
-/

namespace OMA.S_mo_261255

noncomputable def magnitude (S : Finset ℕ) (x : ℝ) : ℝ :=
  ∏ n ∈ S, ‖1 + Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)‖

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ K : ℕ,
      ∃ (N : ℕ) (δ : ℝ) (S : Finset ℕ),
        2 ≤ N ∧ 0 < δ ∧ δ < η ∧ K ≤ S.card ∧ (∀ n ∈ S, n < N) ∧
        (S.card : ℝ) = (1 - δ) * (Real.log N / Real.log 2) ∧
        (∫ x in (0 : ℝ)..1, magnitude S x ^ 2) ≤ C * 2 ^ S.card ∧
        (1 - η) * Real.sqrt (C * 2 ^ S.card) ≤ ∫ x in (0 : ℝ)..1, magnitude S x := by
  sorry

end OMA.S_mo_261255

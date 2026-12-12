import Mathlib

/-!
# A direct bound for the signed average over nonprincipal characters

Source https://mathoverflow.net/questions/264605 (Kevin Smith)

We give an explicit uniform bound, hence in particular O(log X) at
infinity. X is the integer cutoff for both sums. For real x ≥ 1 the
unnormalized sum is unchanged on taking X = ⌊x⌋, and dividing by x
can only decrease the norm. The absolute value is outside all sums.
-/

open Finset
namespace OMA.S_mo_264605
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

open scoped Classical in
def average (X : ℕ) : ℂ :=
  (X:ℂ)⁻¹ * ∑ q ∈ Icc 1 X, (q.totient:ℂ)⁻¹ *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ∑ n ∈ Icc 1 X, χ (n : ZMod q) * (tau n : ℂ)

theorem main : ∀ X : ℕ, 1 ≤ X → ‖average X‖ ≤ 90 * (1 + Real.log X) := by
  sorry

end
end OMA.S_mo_264605

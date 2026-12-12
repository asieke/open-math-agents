import Mathlib

/-!
# Banach spaces at Banach–Mazur distance one

Source: https://mathoverflow.net/questions/286703
Question by James Kilbane (CC BY-SA).
Credit: @asieke

For the requested obstruction unrelated to convexity, we specify different
behavior of the spaces as targets of linear isometries from a fixed third
space, real ℓ∞. The proof uses a rank obstruction for finite systems of
linear equations. In particular the operators being tested need not be
surjective.

The ε formulation states that 1 is the infimum of the products of norms
of an isomorphism and its inverse.
-/

namespace OMA.S_mo_286703

abbrev SeqSpace := lp (fun _ : ℕ => ℝ) ⊤

variable (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def DistanceOne : Prop :=
  (∀ T : X ≃L[ℝ] Y, 1 ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖) ∧
  ∀ ε : ℝ, 0 < ε → ∃ T : X ≃L[ℝ] Y,
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ < 1 + ε

theorem main :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      DistanceOne X Y ∧ Nonempty (SeqSpace →ₗᵢ[ℝ] Y) ∧
      ¬ Nonempty (SeqSpace →ₗᵢ[ℝ] X) ∧ ¬ Nonempty (X ≃ₗᵢ[ℝ] Y) := by
  sorry

end OMA.S_mo_286703

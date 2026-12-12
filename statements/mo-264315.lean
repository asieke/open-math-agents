import Mathlib

/-!
# A uniform upper bound for all cycles together

Source https://mathoverflow.net/questions/264315 (Will Jagy)

We count signed triples, with both signs of the leading coefficient,
using the reduction inequalities and the primitivity condition in the post.
The simultaneous bound on the total count and the lengths of individual
cycles is equivalent to the bound on the total. One traversal of a cycle
up to first return visits distinct members of this same finite set.
-/

namespace OMA.S_mo_264315

abbrev Form := ℤ × ℤ × ℤ

def Reduced (D : ℕ) (f : Form) : Prop :=
  let (a,b,c) := f
  b^2 - 4*a*c = (D:ℤ) ∧ a*c < 0 ∧ |a+c| < b ∧
    Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ¬IsSquare D →
    ∃ S : Finset Form, (∀ f, f ∈ S ↔ Reduced D f) ∧
      (S.card:ℝ) ≤ C * √(D:ℝ) * Real.log D := by
  sorry

end OMA.S_mo_264315

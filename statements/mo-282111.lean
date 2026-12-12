import Mathlib

/-!
# A curve with repeated visits and no retraced portion

Source https://mathoverflow.net/questions/282111

Following the clarification by the asker in the comments on MathOverflow,
a self-contact at each point means a second visit, with retracing excluded.
We use the criterion proposed there by Mikhail Tikhomirov. Two distinct
nontrivial parameter segments cannot be traversed with identical images
at each instant after continuous monotone reparameterizations. The ranges
of the two reparameterizations are the segments. Either orientation and
pauses are allowed.
-/

namespace OMA.S_mo_282111

/-- A continuous traversal of a nondegenerate parameter segment. -/
def Traversal (u : C(unitInterval, unitInterval)) : Prop :=
  (Monotone u ∨ Antitone u) ∧ ∃ t s, u t ≠ u s

theorem main :
    ∃ γ : C(unitInterval, ℝ × ℝ),
      (∀ t, ∃ s, s ≠ t ∧ γ s = γ t) ∧
      ∀ u v : C(unitInterval, unitInterval), Traversal u → Traversal v →
        (∀ t, γ (u t) = γ (v t)) → Set.range u = Set.range v := by
  sorry

end OMA.S_mo_282111

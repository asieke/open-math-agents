import Mathlib

/-!
# A compact set locally but not globally contained in a smooth three-manifold

Source: https://mathoverflow.net/questions/48769
Credit: @asieke. The ambient smooth slice convention also appears in the
proposed statement by @xstreck1 in PR #222138. Petya's comment on
Alexander Lytchak's question suggests normal-bundle obstructions.

The answer is negative with fixed local dimension three in every
ambient dimension at least four. This addresses the qualification that
the local dimension should be small compared with the ambient one.
Submanifolds are smooth embedded submanifolds without boundary. No
global closedness, connectedness or orientability is required of them.
The example is the union of a disk and a twisted band attached to an
interior circle. It does not satisfy the extra hypothesis in the
source concerning topological manifolds with boundary.
-/

open scoped ContDiff
namespace OMA.S_mo_48769

abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Fin N)

def EmbeddedThree {N : ℕ} (S : Set (Ambient N)) : Prop :=
  ∀ p ∈ S, ∃ e : OpenPartialHomeomorph (Ambient N) (Ambient N),
    p ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∃ V : Submodule ℝ (Ambient N), Module.finrank ℝ V = 3 ∧
      e.source ∩ S = e.source ∩ (e ⁻¹' (V : Set (Ambient N)))

theorem main :
    ∀ N : ℕ, 4 ≤ N → ∃ K : Set (Ambient N), IsCompact K ∧
      (∀ p ∈ K, ∃ S : Set (Ambient N), EmbeddedThree S ∧
        ∃ U : Set (Ambient N), IsOpen U ∧ p ∈ U ∧ K ∩ U ⊆ S) ∧
      ¬ ∃ S : Set (Ambient N), EmbeddedThree S ∧ K ⊆ S := by
  sorry

end OMA.S_mo_48769

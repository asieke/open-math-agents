import Mathlib

/-!
# Obstructions to the smooth bornological tensor formula

Source: https://mathoverflow.net/questions/301748
Question by Matthias Ludewig (CC BY-SA). Credit: @asieke

The coefficients in the question are only separated. Use a real normed
space V with its bounded bornology. A can be the scalar smooth functions
with ANY convex bornology. T models the completed bornological product
of A with V, in the Banach disk convention of e.g. Ralf Meyer,
https://arxiv.org/abs/math/9906205.

We use only elementary properties shared by every such product, listed
below. A Banach disk means the injective linear image of a Banach unit
ball. Separation means bounded sets contain no nonzero vector at every
positive scale. The canonical bilinear map sends a singleton times a
unit ball to a bounded set. The universal property gives bounded maps
induced by rank-one operators on V, and if all pure tensors vanished,
the identity and zero on T would agree by uniqueness.

The first obstruction needs no naturality. For V the finitely supported
sequences, no nonzero T can even inject linearly into V. In particular
take U a point (a manifold and also open in dimension zero). Then
C∞(U,V) = V, so no choice of either function space bornology can work.

The second obstruction works on *every* U, even in positive dimension.
If T is nonzero, a linear injection into arbitrary V-valued functions
intertwining just rank-one coefficient operators forces V to be complete.
This weak naturality is required of a canonical tensor identification.
We do not assume it preserves pure tensors or that point evaluations are
bounded. Nothing here rules out formulas with complete coefficients.
-/

namespace OMA.S_mo_301748

open Set Metric
open scoped Pointwise

universe u v w

abbrev SeqSpace := lp (fun _ : ℕ => ℝ) 2

noncomputable def axis (i : ℕ) : SeqSpace := lp.single 2 i (1:ℝ)

noncomputable def c00 : Submodule ℝ SeqSpace := Submodule.span ℝ (range axis)

/-- Necessary properties only, so the obstructions apply more generally. -/
structure ProductData (A : Type u) (V : Type) (T : Type v)
    [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup T] [Module ℝ T] where
  bounded : Set T → Prop
  difference : ∀ s t, bounded s → bounded t → bounded (s - t)
  separated : ∀ s, bounded s → ∀ z : T, (∀ ε : ℝ, 0 < ε → z ∈ ε • s) → z = 0
  disks : ∀ s, bounded s →
    ∃ (D : Type v) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : CompleteSpace D)
      (i : D →ₗ[ℝ] T), Function.Injective i ∧ bounded (i '' closedBall 0 1) ∧
        s ⊆ i '' closedBall 0 1
  tensor : A →ₗ[ℝ] V →ₗ[ℝ] T
  small : ∀ a, bounded (tensor a '' closedBall 0 1)
  determines : (∀ a x, tensor a x = 0) → ∀ z : T, z = 0
  act : (V →L[ℝ] ℝ) → V → T →ₗ[ℝ] T
  act_tensor : ∀ l y a x, act l y (tensor a x) = tensor a (l x • y)
  act_bounded : ∀ l y s, bounded s → bounded (act l y '' s)

theorem main :
    (¬ CompleteSpace c00) ∧
    (∀ (A : Type u) (T : Type v) [AddCommGroup A] [Module ℝ A]
      [AddCommGroup T] [Module ℝ T], ProductData A c00 T →
      (Nontrivial T → ∀ J : T →ₗ[ℝ] c00, ¬ Function.Injective J) ∧
      ¬ Nonempty (T ≃ₗ[ℝ] c00)) ∧
    (∀ (A : Type u) (V : Type) (T : Type v) [AddCommGroup A] [Module ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup T] [Module ℝ T]
      [Nontrivial T] (P : ProductData A V T) (U : Type w) (J : T →ₗ[ℝ] (U → V)),
      Function.Injective J →
      (∀ (l : V →L[ℝ] ℝ) (y : V) (z : T) (t : U),
        J (P.act l y z) t = l (J z t) • y) → CompleteSpace V) := by
  sorry

end OMA.S_mo_301748

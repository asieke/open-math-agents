import Mathlib

/-!
# Weak completion of an injective tensor product of Hölder spaces

Source: https://mathoverflow.net/questions/328252
Question by Liding Yao (CC BY-SA). Credit: @asieke

For the ordinary weak topology, Jochen Wengenroth's comment identifies
the general answer as an algebraic dual. Here is a tensor test with
exact finite interpolation, and an independent coordinate description
of what goes wrong with a characterization by functions.

Work over ℝ. T is a normed tensor product with pure tensors m and
continuous product tests P. We use density of finite sums, continuity of the bilinear test map and
the evaluation rule, so this includes the completed injective tensor
product in the question, for which P(f,g) has norm at most ‖f‖ ‖g‖
by definition of the injective norm. We realize weak completion in
the product of the scalar test lines by closing the evaluation image
(the weak uniformity is the induced one).

For both Hölder factors take the labels X,Y to be the closed domains,
and d,e point evaluations. The only function-space assumptions are
the unit evaluation bound and finite nonnegative interpolation of
a single spike. These hold for every positive nonintegral exponent:
the inhomogeneous norm dominates sup norm, and one can restrict a
smooth compactly supported bump equal to one at the specified point
with support avoiding the other finitely many points.

Given *any* injective sequence of first-variable sites and *any*
summable strictly positive weights, adjoin a row of tests averaging
over these sites. On an actual tensor the averages are determined by
the values. In weak completion all entries of the augmented matrix
can be prescribed independently, even by a continuous linear section
for the product topologies. In particular the zero function hides a
whole product of scalar lines. Neither boundedness nor any regularity
on the grid is forced.
-/

namespace OMA.S_mo_328252

open Set

abbrev D (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

variable {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]

def Algebraic (m : E → F → T) :=
  Submodule.span ℝ (range (fun z : E × F => m z.1 z.2))

def WeakCompletion (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] :=
  closure (range (fun t : T => fun f : D T => f t))

def Samples {X : Type} (d : X → D E) : Prop :=
  (∀ x, ‖d x‖ ≤ 1) ∧
  ∀ (s : Finset X) (x : X), x ∉ s →
    ∃ u, d x u = 1 ∧ (∀ y ∈ s, d y u = 0) ∧ ∀ z, 0 ≤ d z u

theorem main :
    ∀ (E F T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
      (m : E → F → T) (P : D E →L[ℝ] D F →L[ℝ] D T),
      Dense (Algebraic m : Set T) →
      (∀ f g u v, P f g (m u v) = f u * g v) →
      (∀ w : D T → ℝ,
        (w ∈ WeakCompletion T ↔ ∃ L : D T →ₗ[ℝ] ℝ, ⇑L = w) ∧
        (w ∈ WeakCompletion T ↔ ∀ s : Finset (D T),
          ∃ t ∈ Algebraic m, ∀ f ∈ s, f t = w f)) ∧
      ∀ (X Y : Type) (d : X → D E) (e : Y → D F), Samples d → Samples e →
        ∀ (x : ℕ ↪ X) (a : ℕ → ℝ), (∀ n, 0 < a n) → Summable a →
          ∃ M : D E, (∀ u, HasSum (fun n => a n * d (x n) u) (M u)) ∧
            (∀ t y, HasSum (fun n => a n * P (d (x n)) (e y) t) (P M (e y) t)) ∧
            ∃ S : ((Option X × Y) → ℝ) →ₗ[ℝ] (D T → ℝ),
              Continuous S ∧ ∀ b, S b ∈ WeakCompletion T ∧
                (∀ r y, S b (P (d r) (e y)) = b (some r,y)) ∧
                ∀ y, S b (P M (e y)) = b (none,y) := by
  sorry

end OMA.S_mo_328252

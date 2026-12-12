import Mathlib

/-!
# Recognizing projective tensors of Lipschitz functions

Source: https://mathoverflow.net/questions/414581
Question by Yury Korolev (CC BY-SA). Credit: @asieke

We answer the membership question in the post, i.e. describe precisely
the functions obtained by evaluating projective tensors. We use Ryan's
series description quoted by the author, normalizing the two factors to
the unit ball and absorbing their norms into the coefficients. Taking
the infimum over admissible budgets gives the quotient norm on functions.
No identification of all jointly Lipschitz functions with operators on
the Lipschitz-free space is needed.

Take D with its ordinary metric, or equip it with its snowflake metric
before applying the theorem. The result holds for all pointed compact
metric spaces. The tests are finite real matrix problems with a common
summable sequence of weights. The rows of each matrix are indexed by
the sample points and its columns by the first N indices. Neither matrix
needs to agree with a choice made for any other sample or stage.
Variables off the finite sample and after column N are immaterial.

The common control over the tails matters. On *every* infinite compact
D there is even a jointly Lipschitz kernel, zero on the two axes, whose
every finite submatrix agrees exactly with a convex combination of
unit rank-one kernels. Yet it fails the test for every finite budget.
-/

namespace OMA.S_mo_414581

open Set

variable {D : Type} [MetricSpace D]

def UnitLip (e : D) (u : D → ℝ) : Prop :=
  u e = 0 ∧ ∀ x y, |u x - u y| ≤ dist x y

def Projective (e : D) (G : D → D → ℝ) (B : ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (u v : ℕ → D → ℝ),
    (∀ n, 0 ≤ a n) ∧ Summable a ∧ (∑' n, a n) ≤ B ∧
    (∀ n, UnitLip e (u n)) ∧ (∀ n, UnitLip e (v n)) ∧
    ∀ x y, HasSum (fun n => a n * u n x * v n y) (G x y)

def FiniteTests (e : D) (G : D → D → ℝ) (B : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧ (∑' n, a n) ≤ B ∧
    ∀ (F : Finset D) (N : ℕ), e ∈ F →
      ∃ U V : ℕ → D → ℝ,
        (∀ n < N, U n e = 0 ∧ V n e = 0 ∧
          ∀ x ∈ F, ∀ y ∈ F, |U n x - U n y| ≤ dist x y ∧ |V n x - V n y| ≤ dist x y) ∧
        ∀ x ∈ F, ∀ y ∈ F, ∀ m ≤ N,
          |G x y - ∑ n ∈ Finset.range m, a n * U n x * V n y| ≤
            ((∑' n, a n) - ∑ n ∈ Finset.range m, a n) * dist x e * dist y e

def FiniteUnitBound (e : D) (G : D → D → ℝ) : Prop :=
  ∀ F : Finset D, ∃ H ∈ convexHull ℝ
    {Z : D → D → ℝ | ∃ u v, UnitLip e u ∧ UnitLip e v ∧ Z = fun x y => u x * v y},
    ∀ x ∈ F, ∀ y ∈ F, H x y = G x y

theorem main : ∀ (D : Type) [MetricSpace D] [CompactSpace D] (e : D),
    (∀ (G : D → D → ℝ) (B : ℝ), Projective e G B ↔ FiniteTests e G B) ∧
    (∀ (G : D → D → ℝ) (B : ℝ), Projective e G B →
      (∃ L, LipschitzWith L (fun z : D × D => G z.1 z.2)) ∧
      ∀ x x' y y', |G x y - G x' y - G x y' + G x' y'| ≤ B * dist x x' * dist y y') ∧
    (Infinite D → ∃ G : D → D → ℝ,
      (∀ x, G x e = 0 ∧ G e x = 0) ∧
      (∃ L, LipschitzWith L (fun z : D × D => G z.1 z.2)) ∧
      (∀ x x' y y', |G x y - G x' y - G x y' + G x' y'| ≤ dist x x' * dist y y') ∧
      FiniteUnitBound e G ∧ ¬ ∃ B, Projective e G B) := by
  sorry

end OMA.S_mo_414581

import Mathlib

/-!
# Clifford relations in the direct sum of completed projective powers

Source: https://mathoverflow.net/questions/308982
Question by Eugene Rabinovich (CC BY-SA). Credit: @asieke

Use Hausdorff locally convex spaces, the locally convex direct sum
topology and unital algebras. The topological ideal means the smallest
closed two-sided ideal. As the comments suggest, take the closure of
the algebraically generated ideal. Separate continuity of multiplication
suffices. Indeed each fixed multiplier has finite degree support and
its restrictions to individual summands are continuous. No claim of
joint continuity of multiplication on the direct sum is needed.

We specify the underlying vector space T of the sum by the defining
LINEAR mapping properties of the summands and the coproduct, combined
as Powers below. A continuous linear map to any complete Hausdorff
locally convex space is specified by arbitrary continuous multilinear
maps on all the powers. The empty product is the unit. This assumption
does not involve extending algebra homomorphisms or any Clifford relation.
The map j is the usual inclusion of degree one, so words are the simple
tensors. A quotient C is specified by its algebra map, kernel and quotient
topology, to avoid dependence on a particular presentation.

We prove Hausdorffness and the extension property for continuous LINEAR
maps into any complete Hausdorff locally convex algebra with continuous
multiplication. This covers algebra objects for the completed projective
product. Even if completeness is not required separately, multiplication
after tensoring with the unit retracts the completion onto the algebra.
No symmetry, bilinearity or continuity assumptions on q are needed.

Two distinctions are essential.
* For V the countable product of real lines and q zero, the algebraic
  ideal is never closed. The theorem applies to *any* such sum, using
  its completeness (locally convex direct sum of complete spaces) and
  continuity of the simple tensor map in degree two. The infinite
  diagonal is detected by scalar degree-two coordinates.
* A merely continuous map as printed need not work. Even in a finite
  matrix algebra the zero-form relation permits a nonzero constant
  square-zero matrix. No linear extension can take that value at zero.
-/

namespace OMA.S_mo_308982

open Set Topology

variable {V T : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [Ring T] [Algebra ℝ T] [TopologicalSpace T]

def LinearUP (j : V →L[ℝ] T) (B : Type) [AddCommGroup B] [Module ℝ B]
    [TopologicalSpace B] : Prop :=
  ∀ F : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) B,
    ∃! f : T →L[ℝ] B, ∀ n (v : Fin n → V), f (((List.ofFn v).map j).prod) = F n v

def Powers (j : V →L[ℝ] T) : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Module ℝ B] [UniformSpace B] [IsUniformAddGroup B]
    [ContinuousSMul ℝ B] [LocallyConvexSpace ℝ B] [CompleteSpace B] [T2Space B],
      LinearUP j B

noncomputable def raw (j : V →L[ℝ] T) (q : V → V → ℝ) : Submodule ℝ T :=
  Submodule.span ℝ {z | ∃ (a b : T) (x y : V),
    z = a * (j x * j y + j y * j x - (2 * q x y) • (1:T)) * b}

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

theorem main :
    (∀ (V T : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [Ring T] [Algebra ℝ T] [TopologicalSpace T] [IsTopologicalAddGroup T]
      [SeparatelyContinuousMul T] (j : V →L[ℝ] T) (q : V → V → ℝ),
      Powers j →
      (∀ z ∈ closure (raw j q : Set T), ∀ a : T,
        z*a ∈ closure (raw j q : Set T) ∧ a*z ∈ closure (raw j q : Set T)) ∧
      ∀ (C : Type) [Ring C] [Algebra ℝ C] [TopologicalSpace C] [IsTopologicalAddGroup C]
        (π : T →ₐ[ℝ] C), IsQuotientMap π →
        (∀ z, π z = 0 ↔ z ∈ closure (raw j q : Set T)) →
        T2Space C ∧
        ∀ (A : Type) [Ring A] [Algebra ℝ A] [UniformSpace A] [IsUniformAddGroup A]
          [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A] [CompleteSpace A] [T2Space A]
          [ContinuousMul A] (φ : V →L[ℝ] A),
          (∀ x y, φ x * φ y + φ y * φ x = (2*q x y) • (1:A)) →
          ∃! F : C →ₐ[ℝ] A, Continuous F ∧ ∀ x, F (π (j x)) = φ x) ∧
    (∀ (T : Type) [Ring T] [Algebra ℝ T] [UniformSpace T] [IsUniformAddGroup T]
      [ContinuousSMul ℝ T] [LocallyConvexSpace ℝ T] [CompleteSpace T]
      [SeparatelyContinuousMul T] (j : (ℕ → ℝ) →L[ℝ] T),
      Powers j → Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => j p.1 * j p.2) →
      ¬ IsClosed (raw j (fun _ _ => 0) : Set T)) ∧
    (∃ φ : ℝ → M, Continuous φ ∧ (∀ x y, φ x * φ y + φ y * φ x = 0) ∧
      ∀ (C : Type) [Ring C] [Algebra ℝ C] (i : ℝ →ₗ[ℝ] C),
        ¬ ∃ F : C →ₐ[ℝ] M, ∀ x, F (i x) = φ x) := by
  sorry

end OMA.S_mo_308982

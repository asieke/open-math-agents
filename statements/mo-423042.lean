import Mathlib

/-!
# Recovering H(2) in a two-step centralizer and the limits of a tower analogue

Source: https://mathoverflow.net/questions/423042 (Jeanne Scott)
Related work: Molev and Olshanski, Degenerate affine Hecke algebras
and centralizer construction for the symmetric groups, arXiv:math/0002165.
Credit: @asieke

First question. One can even work just with the third two-step centralizer.
It is ℂ[S₃], since S₁ is trivial. Use its Wedderburn coordinates, given
by the trivial, sign and standard representations. On the two-dimensional
block take the ordered spectral parameters a,b and the swap. Extend over
the scalar blocks as displayed below. The subalgebra of families generated
by these three sections has the universal property of H(2). Thus evaluation
on any triples in the question factors uniquely through it. No marked
Jucys–Murphy family or inverse system of the centralizers is needed in
the construction. Changes of Wedderburn coordinates just transport it.

Second question. There are two readings of the vector space condition.

* As stated, an isomorphism of vector spaces exists. Write C n for
  the two-step centralizer at level n+2, so C 0 is the second algebra
  of the tower. The given consecutive commuting Jucys–Murphy pair
  defines the polynomial map jm n. Its second generator at one level
  and first at the next are the same tower element. Our construction
  respects any such data, hence also the compatibility under inclusion.
  Use polynomial sections with finite changes. They have a split
  polynomial quotient, interpolate arbitrary values on every finite
  list of levels, and are determined by their polynomial and their
  level evaluations. In particular the evaluations are surjective.

* A PBW requirement that the ordered products of powers of Y₁,Y₂
  followed by d basis directions span, for d = dim C 0, fails in
  general. On a two-step path block of size N the consecutive JM
  elements are diagonal and the center from two levels down acts by
  scalars. The theorem forces N ≤ d. For example, use the strictly
  increasing tower ℂ ⊂ ℂ² ⊂ M₂ ⊂ (M₂)⁵ ⊂ M₁₀, followed by repeated
  doubling to two copies and inclusion as diagonal blocks. All
  restrictions are multiplicity-free. The inclusions before M₁₀ are
  constant tuples, diagonal matrices, constant tuples and diagonal
  blocks in order. The restriction from M₁₀ to M₂ has five paths.
  The centralizer is M₅, with the previous center scalar, but d = 4.
-/

namespace OMA.S_mo_423042
open Matrix
open scoped TensorProduct Classical
noncomputable section

inductive Gen
  | x | y | s

def Relations {A : Type} [Ring A] (u : Gen → A) :=
  u .x * u .y = u .y * u .x ∧
  u .s * u .s = 1 ∧ u .s * u .y = u .x * u .s + 1

abbrev Third := ℂ × ℂ × Matrix (Fin 2) (Fin 2) ℂ
abbrev Family := (ℂ × ℂ) → Third

def sections : Gen → Family
  | .x => fun z => (0,0,!![z.1,-1;0,z.2])
  | .y => fun z => (1,-1,!![z.2,1;0,z.1])
  | .s => fun _ => (1,-1,!![0,1;1,0])

def evaluate : FreeAlgebra ℂ Gen →ₐ[ℂ] Family := FreeAlgebra.lift ℂ sections

abbrev Hecke := evaluate.range

abbrev Plane := MvPolynomial (Fin 2) ℂ

def EventuallyPolynomial {C : ℕ → Type} [∀ i, Ring (C i)] [∀ i, Algebra ℂ (C i)]
    (jm : ∀ i, Plane →ₐ[ℂ] C i) :=
  ∃ (H : Type) (_ : Ring H) (_ : Algebra ℂ H)
    (includeP : Plane →ₐ[ℂ] H) (tail : H →ₐ[ℂ] Plane) (atLevel : ∀ i, H →ₐ[ℂ] C i),
    (tail.comp includeP = AlgHom.id ℂ Plane) ∧
    (∀ i, (atLevel i).comp includeP = jm i) ∧
    (∀ h, ∃ N, ∀ i ≥ N, atLevel i h = jm i (tail h)) ∧
    (∀ P (u : ∀ i, C i) (s : Finset ℕ), ∃ h, tail h = P ∧ ∀ i ∈ s, atLevel i h = u i) ∧
    Function.Injective (fun h => (tail h,fun i => atLevel i h)) ∧
    Nonempty (H ≃ₗ[ℂ] Plane ⊗[ℂ] C 0)

def OrderedSpan {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (x y : A) (v : Fin d → A) :=
  Submodule.span ℂ (Set.range (fun p : ℕ × ℕ × Fin d => x^p.1 * y^p.2.1 * v p.2.2)) = ⊤

theorem main :
    Relations sections ∧
    (∀ {A : Type} [Ring A] [Algebra ℂ A] (u : Gen → A), Relations u →
      ∃! φ : Hecke →ₐ[ℂ] A, φ.comp evaluate.rangeRestrict = FreeAlgebra.lift ℂ u) ∧
    (∀ {C : ℕ → Type} [∀ i, Ring (C i)] [∀ i, Algebra ℂ (C i)]
      [∀ i, FiniteDimensional ℂ (C i)] [Nontrivial (C 0)]
      (jm : ∀ i, Plane →ₐ[ℂ] C i), EventuallyPolynomial jm) ∧
    (∀ {A : Type} [Ring A] [Algebra ℂ A] {N d : ℕ} (x y : A) (v : Fin d → A)
      (φ : A →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ),
      OrderedSpan x y v →
      (∃ a b, φ x = diagonal a ∧ φ y = diagonal b) →
      Algebra.adjoin ℂ (Set.range φ ∪ Set.range (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ))) = ⊤ →
      N ≤ d) := by
  sorry

end
end OMA.S_mo_423042

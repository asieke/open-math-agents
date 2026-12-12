import Mathlib

/-!
# A character deformation of the symmetric-group tower

Source: https://mathoverflow.net/questions/410764
Credit: @asieke

The question uses the fixed Schur labels s_λ. By the ordinary Frobenius
formula recalled there, the coefficient of p_μ in s_λ is χ^λ(μ)/z_μ.
The requested values are therefore χ^λ(μ) times the product of the
new cycle weights. We work directly with those character tables.
As in the question Rep(S∞) denotes the tower of finite symmetric groups.

A distinction about characters matters. On the original group, even
degree one is impossible for generic parameters. The trace at the
identity would have to be a natural number. We give a deformation in
the category of representations with an invertible endomorphism, i.e.,
representations of S_d × ℤ. Read the ordinary character at (σ,1), where
1 generates ℤ. This convention for a deformed trace allows arbitrary
characteristic-zero fields, including the rational function field.
The construction is functorial on the whole representation category,
so one may in particular take all the irreducibles of the question.

In any bounded part of the tower one finite alphabet suffices, even
with two independent parameters. Tensor each representation with the
space of colorings, with the symmetric group permuting positions.
The central generator rotates the colors and pays the product of edge
weights. We build the alphabet with the triangular recursion for big
Witt coordinates. There is at most one ring of each size. Enlarging
the cutoff embeds the old colors, respecting rotation and weights.
The character at the generator stabilizes as soon as all cycle lengths
are in range. On disjoint blocks even the matrices factor. These facts
allow arbitrary degrees, disjoint products and restriction to blocks.
At undeformed weights the alphabet already consists of a single color.

There is also a version preserving the representation labels. Take the
crossed product of the matrix algebra on colorings by S_d acting by
place permutation. The marked elements U[σ] act by the matrices below.
The character in question is the trace at wheel[σ]. For nonzero
one-cycle weight we prove that the lift on modules is fully faithful,
including all intertwiners. This algebra is a matrix enlargement of the
group algebra (the place action is inner). The parameters occur in
the marked elements and the alphabet. No nontrivial flat deformation
of the multiplication on the original group algebra is asserted.

For related approaches to specializations of the pairing see
Carlsson and Licata, A Littlewood-Richardson rule for the Macdonald
inner product and bimodules over wreath products, and Licata, Rosso
and Savage, arXiv:1610.01862. Here the proof uses finite weighted
permutations and applies to arbitrary prescribed cycle weights.
-/

namespace OMA.S_mo_410764
open Matrix Equiv
open scoped Kronecker Classical
noncomputable section

structure Palette (K : Type) [Zero K] where
  C : Type
  [fin : Fintype C]
  rot : Perm C
  toll : C → K
  nz : ∀ i, toll i ≠ 0

instance {K : Type} [Zero K] (A : Palette K) : Fintype A.C := A.fin

variable {K X Y B B' : Type} [Field K]

def Embeds (A A' : Palette K) : Prop :=
  ∃ f : A.C ↪ A'.C, ∀ x, A'.rot (f x) = f (A.rot x) ∧ A'.toll (f x) = A.toll x

def places (A : Palette K) (s : Perm X) : Matrix (X → A.C) (X → A.C) K :=
  of fun f g => if f = g ∘ s.symm then 1 else 0

def wheel (A : Palette K) (X : Type) [Fintype X] : Matrix (X → A.C) (X → A.C) K :=
  of fun f g => if f = A.rot ∘ g then ∏ x, A.toll (g x) else 0

def convertMap (A : Palette K) (X : Type) [Fintype X] (M : Matrix B B' K) :=
  M ⊗ₖ (1 : Matrix (X → A.C) (X → A.C) K)

def moved (A : Palette K) (s : Perm X) (M : Matrix B B K) :=
  M ⊗ₖ places A s

def central (A : Palette K) (X B : Type) [Fintype X] [DecidableEq B] :=
  (1 : Matrix B B K) ⊗ₖ wheel A X

/-- The alphabet functor respects intertwiners and gives an actual
representation of the central extension for every input representation. -/
def Functorial (A : Palette K) : Prop :=
  ∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq B]
    (V : Perm X →* Matrix B B K),
    (∃ R : Perm X × Multiplicative ℤ →* Matrix (B × (X → A.C)) (B × (X → A.C)) K,
      (∀ s, R (s,1) = moved A s (V s)) ∧
      R (1, Multiplicative.ofAdd 1) = central A X B ∧
      ∀ s, R (s, Multiplicative.ofAdd 1) = moved A s (V s) * central A X B) ∧
    ∀ (B' : Type) [Fintype B'] [DecidableEq B'] (W : Perm X →* Matrix B' B' K)
      (M : Matrix B B' K), (∀ s, V s * M = M * W s) →
        (∀ s, moved A s (V s) * convertMap A X M =
          convertMap A X M * moved A s (W s)) ∧
        central A X B * convertMap A X M = convertMap A X M * central A X B'

def MapLaws (A : Palette K) : Prop :=
  ∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq B],
    convertMap A X (1 : Matrix B B K) = 1 ∧
    ∀ (B' B'' : Type) [Fintype B'] (M : Matrix B B' K) (N : Matrix B' B'' K),
      convertMap A X (M * N) = convertMap A X M * convertMap A X N

def Blocks (A : Palette K) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (s : Perm X) (t : Perm Y)
    (f g : X ⊕ Y → A.C),
    places A (s.sumCongr t) f g =
      places A s (f ∘ Sum.inl) (g ∘ Sum.inl) * places A t (f ∘ Sum.inr) (g ∘ Sum.inr) ∧
    wheel A (X ⊕ Y) f g =
      wheel A X (f ∘ Sum.inl) (g ∘ Sum.inl) * wheel A Y (f ∘ Sum.inr) (g ∘ Sum.inr)

def marked (A : Palette K) (s : Perm X) (M : Matrix B B K) [Fintype X]
    (U : Matrix (X → A.C) (X → A.C) K) := M ⊗ₖ (U * places A s)

def Crossed (A : Palette K) : Prop :=
  ∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq B]
    (V : Perm X →* Matrix B B K),
    (∀ s t U Z, marked A s (V s) U * marked A t (V t) Z =
      marked A (s*t) (V (s*t)) (U * places A s * Z * places A s.symm)) ∧
    (∀ s, marked A s (V s) (wheel A X) = moved A s (V s) * central A X B) ∧
    (Nonempty A.C →
      ∀ (B' : Type) [Fintype B'] [DecidableEq B'] (W : Perm X →* Matrix B' B' K)
        (N : Matrix (B × (X → A.C)) (B' × (X → A.C)) K),
        (∀ s U, marked A s (V s) U * N = N * marked A s (W s) U) ↔
          ∃! M : Matrix B B' K, convertMap A X M = N ∧ ∀ s, V s * M = M * W s)

/-- Cycle lengths are indexed by their predecessors, including 0 for
a fixed point. Labelling positions by cycles gives class representatives. -/
abbrev Slots {I : Type} (d : I → ℕ) := Σ i, Fin (d i + 1)

def around {I : Type} (d : I → ℕ) : Perm (Slots d) where
  toFun x := ⟨x.1, x.2 + 1⟩
  invFun x := ⟨x.1, x.2 - 1⟩
  left_inv x := by simp
  right_inv x := by simp

def Character (A : Palette K) (D : ℕ) (c : ℕ → K) : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → ℕ), (∀ i, d i < D) →
    ∀ (B : Type) [Fintype B] [DecidableEq B] (V : Perm (Slots d) →* Matrix B B K),
      (moved A (around d) (V (around d)) * central A (Slots d) B).trace =
        (V (around d)).trace * ∏ i, c (d i+1)

def Realizes (K : Type) [Field K] (c : ℕ → K) : Prop :=
  ∃ A : ℕ → Palette K,
    (∀ D, Functorial (A D) ∧ MapLaws (A D) ∧ Blocks (A D) ∧ Character (A D) D c ∧
      Fintype.card (A D).C ≤ ∑ j ∈ Finset.range D, (j+1)) ∧
    (∀ D, Crossed (A D) ∧ (0 < D → c 1 ≠ 0 → Nonempty (A D).C)) ∧
    (∀ D E, D ≤ E → Embeds (A D) (A E)) ∧
    ((∀ n, 0 < n → c n = 1) → ∀ D, 0 < D →
      Fintype.card (A D).C = 1 ∧ ∀ x, (A D).toll x = 1)

theorem main : ∀ (K : Type) [Field K] [CharZero K],
    (∀ z : K, (∀ n : ℕ, (n:K) ≠ z) →
      ¬ ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
        (V : Perm Unit →* Matrix B B K), (V 1).trace = z) ∧
    (∀ α : K, Realizes K (fun _ => α)) ∧
    (∀ q t : K, (∀ n : ℕ, 0 < n → t^n ≠ 1) →
      Realizes K (fun n => (1-q^n)/(1-t^n))) ∧
    (∀ c : ℕ → K, Realizes K c) := by
  sorry

end
end OMA.S_mo_410764

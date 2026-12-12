import Mathlib

/-!
# Complementary links and the three Koszul inversions

Source https://mathoverflow.net/questions/194888 (Tom Copeland)
Credit: @asieke

One answer is a cube of cuts on a coloured tree. We illustrate the mechanism
on monomial quadratic data, then allow arbitrary field weights on the links.
For context see Drake's inversion theorem for labelled trees, the discussion
of monomial relations in Bremner and Dotsenko, Algebraic Operads, and the
Legendre transformation in Getzler and Kapranov, Modular operads §7.

Take a finite alphabet of unary or binary operations. Allow a link from
colour i to colour j when A i j is one. Kill the other two-vertex monomials,
using the same rule in either slot. In the diagonal monomial pairing,
orthogonal relations exchange allowed and forbidden links. The first
identity below verifies this separately for each input slot.

A Koszul cut puts an allowed tree on top and a forest of complementary
trees below. Every edge crossing the cut is unconstrained. For each fixed
nonempty underlying tree, the cuts form either the empty set or a Boolean
cube with a free coordinate. Its differential changes one free bit, with
the usual sign from earlier bits. Flipping back in the first coordinate
gives a contraction. This explains the cancellation behind inversion.

The same first-vertex decomposition works for links of arbitrary weight
A and dual weight 1-A. For words we mark each letter by X. For planar
binary trees we mark each leaf by X. A vertex of colour i contributes w i,
and the dual signs are obtained by negating w. Each branch series Y i
includes the link from a prospective parent of colour i. At the root
that link is absent. The theorem proves existence and uniqueness of the
series as well as the two inversions.

For symmetric links there is also no preferred orientation on an edge.
The cyclic potential counts an isolated edge, then trees with a distinguished
internal vertex minus trees with a distinguished internal edge, with cyclic
symmetry factors 1/3 and 1/2. Thus the unpointed series has an explicit
formula. Pointing an external leg differentiates it to the rooted series.
We prove both Legendre identities for this vertex-minus-edge expression.
-/

namespace OMA.S_mo_194888

open PowerSeries Finset

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Vertices are numbered with parents first. B marks lower vertices. -/
def Cut {n : ℕ} (E A : Fin n → Fin n → Prop) (B : Bits n) : Prop :=
  ∀ i j, E i j →
    (B i = true → B j = true ∧ ¬ A i j) ∧
    (B j = false → B i = false ∧ A i j)

def Free {n : ℕ} (E A : Fin n → Fin n → Prop) (i : Fin n) : Prop :=
  (∀ j, E j i → A j i) ∧ (∀ j, E i j → ¬ A i j)

variable {R : Type} [Field R]

/-- Differential on the cut cube, decomposed at its first free coordinate. -/
def D : (n : ℕ) → (Bits n → R) → Bits n → R
  | 0, _, _ => 0
  | n+1, f, b =>
    if b 0 then
      f (Fin.cons false (Fin.tail b)) -
      D n (fun t => f (Fin.cons true t)) (Fin.tail b)
    else D n (fun t => f (Fin.cons false t)) (Fin.tail b)

def H (n : ℕ) (f : Bits (n+1) → R) (b : Bits (n+1)) : R :=
  if b 0 then 0 else f (Fin.cons true (Fin.tail b))

variable {I : Type} [Fintype I]

def dual (A : I → I → R) (i j : I) : R := 1 - A i j

/-- false for unary words, true for binary trees. -/
noncomputable def base (binary : Bool) : PowerSeries R :=
  if binary then X else 1

noncomputable def node (binary : Bool) (c : R) (Y : PowerSeries R) : PowerSeries R :=
  if binary then C c * Y ^ 2 else C c * (X * Y)

def Branches (binary : Bool) (A : I → I → R) (w : I → R)
    (Y : I → PowerSeries R) : Prop :=
  (∀ i, constantCoeff (Y i) = constantCoeff (base binary : PowerSeries R)) ∧
  ∀ i, Y i = base binary + ∑ j, C (A i j) * node binary (w j) (Y j)

noncomputable def root (binary : Bool) (w : I → R) (Y : I → PowerSeries R) : PowerSeries R :=
  base binary + ∑ j, node binary (w j) (Y j)

noncomputable def cyclic (A : I → I → R) (w : I → R) (Y : I → PowerSeries R) : PowerSeries R :=
  C (1/2 : R) * X ^ 2 +
  C (1/3 : R) * (∑ i, C (w i) * (Y i) ^ 3) -
  C (1/2 : R) * (∑ i, ∑ j, C (A i j) * node true (w i) (Y i) * node true (w j) (Y j))

theorem main :
    (∀ (I : Type) [Fintype I] (A : I → I → Prop) (y : I → I → ℚ),
      (∀ x : I → I → ℚ, (∀ i j, A i j → x i j = 0) →
        ∑ i, ∑ j, x i j * y i j = 0) ↔ ∀ i j, ¬ A i j → y i j = 0) ∧
    (∀ n : ℕ, 0 < n → ∀ E A : Fin n → Fin n → Prop,
      (∀ i j, E i j → i < j) → (∀ i j k, E i k → E j k → i = j) →
      (∃ b, Cut E A b) →
      (∃ i, Free E A i) ∧
      Function.Bijective (fun b : {b // Cut E A b} => fun i : {i // Free E A i} => b.val i.val)) ∧
    (∀ n (f : Bits (n+1) → ℚ), D (n+1) (D (n+1) f) = 0 ∧
      D (n+1) (H n f) + H n (D (n+1) f) = f) ∧
    ∀ (I R : Type) [Fintype I] [Field R] [CharZero R] (A : I → I → R) (w : I → R),
      (∀ binary, ∃! Y, Branches binary A w Y) ∧
      (∀ Y Z, Branches false A w Y → Branches false (dual A) (-w) Z →
        root false w Y * root false (-w) Z = 1) ∧
      ∀ Y Z, Branches true A w Y → Branches true (dual A) (-w) Z →
        let F := root true w Y
        let G := root true (-w) Z
        let P := cyclic A w Y
        let Q := cyclic (dual A) (-w) Z
        F.subst G = X ∧ G.subst F = X ∧
        ((∀ i j, A i j = A j i) →
          derivative R P = F ∧ derivative R Q = G ∧
          P + Q.subst F = X * F ∧ Q + P.subst G = X * G) := by
  sorry

end OMA.S_mo_194888

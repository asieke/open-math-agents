import Mathlib

/-!
# Pointing Frobenius cycles in the fixed flag formula

Source: https://mathoverflow.net/questions/412593
Background: J. A. Green, The characters of the finite general linear
groups, Trans. Amer. Math. Soc. 80 (1955), 402–447.
I. G. Macdonald, Symmetric Functions and Hall Polynomials, chapters II–IV.
Credit: @asieke

Use the usual Hall formula for the Green polynomial in GL:
for successive cycle lengths sum over stable flags with these
increments, attaching ∏_{i=1}^{l-1}(1-Q^i) to each nonzero
subquotient, where l is its number of Jordan blocks. This is the
one-part Green polynomial and Hall multiplication counts the flags.
We give a cancellation argument directly in this combinatorial
model, simultaneously for all intervals. It works for nonsplit s
and arbitrary unipotent parts.

Here is the dictionary for the source formula. For g = su over
𝔽_q index by j the Frobenius orbits of eigenvalues of s and let d_j
be the orbit sizes. In component j work over Q_j = q^(d_j) with
nilpotent N = u - 1. The poset P_j consists of N-stable subspaces,
r_j is dimension over this extension field. A g-stable subspace
is equivalently a tuple in ∏ P_j by primary decomposition, of
dimension ∑ d_j r_j. Thus products of the rank-selection matrices
are ordinary flag counts.

The input from the primary lattices is just the geometry of the
radical interval. In [x,y] put rad(x,y) = x + Ny. For x ≤ z ≤ y
one has rad(x,y) ≤ z iff rad(z,y) = z. The interval from rad(x,y)
to y is the full subspace lattice of y/(x+Ny), whose dimension l
is the block count. It is positive when x < y by nilpotence.
Its codimension counts are the Gaussian numbers, encoded by
Pascal recursion: modulo a fixed line, a subspace of codimension k
has one inverse image of codimension k and Q^(m-k) complements
of codimension k+1 in dimension m+1. Equivalently fix a hyperplane:
an intersection of codimension k in that hyperplane has one lift
of codimension k+1 and Q^k lifts of codimension k. We use the latter.

In the torus sum, h⁻¹ s h lies in the maximal algebraic torus T_w
exactly when h T_w h⁻¹ centralizes s. The centralizer normalization
removes the constant fiber size (first assertion). In eigenline
coordinates a conjugate in T_w amounts to a Frobenius-compatible
assignment of eigenvalues with the prescribed multiplicities,
since semisimple rational classes in GL are determined by those
multiplicities. On a cycle of length k choose j and the initial
one of d_j phases. This is possible for d_j dividing k, and
consumes k/d_j copies of the orbit in component j. The matrix
jump below records precisely this condition and Hall weight.
Extracting the bottom-to-top entry enforces the multiplicities.
Multiplication over the cycles interleaves the independent flags
of the components in the order of those cycles. Summing their
phase choices thus implements the normalized torus sum.

permSum sums over permutations in ordered cycle notation, taking
the cycle of the least remaining letter first. For length i+1
in a set of n+1 letters, its other i entries are an ordered sample
of distinct labels out of n. The remaining labels are standardized.
The raw block sums are multiplied for the successive Levi blocks.
The final identity clears |W_L|, the product of their factorials.
-/

namespace OMA.S_mo_412593
open Finset
open scoped Classical
noncomputable section

def gaussian (Q : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => gaussian Q n fun k => f (k+1) + Q^k * f k

structure Primary (P : Type) [PartialOrder P] [Fintype P] where
  Q : ℤ
  r : P → ℕ
  strict : StrictMono r
  rad : P → P → P
  lo : ∀ x y, x ≤ y → x ≤ rad x y
  hi : ∀ x y, x ≤ y → rad x y ≤ y
  proper : ∀ x y, x < y → rad x y < y
  threshold : ∀ x z y, x ≤ z → z ≤ y → (rad x y ≤ z ↔ rad z y = z)
  geometry : ∀ x y, x ≤ y → ∀ f : ℕ → ℤ,
    (∑ z : P, if rad x y ≤ z ∧ z ≤ y then f (r y - r z) else 0) =
      gaussian Q (r y - r (rad x y)) f

variable {P : Type} [PartialOrder P] [Fintype P]

def factor (Q : ℤ) (l : ℕ) : ℤ := ∏ i ∈ range (l-1), (1-Q^(i+1))

def single (p : Primary P) (x y : P) : ℤ :=
  if x < y then factor p.Q (p.r y - p.r (p.rad x y)) else 0

def permSum {V : Type} [AddCommMonoid V] : ℕ → (List ℕ → V) → V
  | 0, f => f []
  | n+1, f => ∑ i : Fin (n+1), n.descFactorial i •
      permSum (n-i.val) (fun w => f ((i.val+1)::w))
termination_by n => n

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
  [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ)

abbrev Space (X : J → Type) := ∀ j, X j
abbrev Table (X : J → Type) := Matrix (Space X) (Space X) ℤ
abbrev Phase (d : J → ℕ) := Σ j, Fin (d j)

def dim (x : Space X) : ℕ := ∑ j, d j * (p j).r (x j)

def flag (k : ℕ) : Table X := Matrix.of fun x y =>
  if x ≤ y ∧ dim p d y - dim p d x = k then 1 else 0

def jump (k : ℕ) (c : Phase d) : Table X := Matrix.of fun x y =>
  if dim p d y - dim p d x = k ∧ (∀ j, j ≠ c.1 → x j = y j)
    then single (p c.1) (x c.1) (y c.1) else 0

def green : List ℕ → Table X
  | [] => 1
  | k::w => (∑ c : Phase d, jump p d k c) * green w

def fixed : List ℕ → Table X
  | [] => 1
  | k::w => flag p d k * fixed w

def raw : List ℕ → Table X
  | [] => 1
  | k::w => permSum k (green p d) * raw w

def Chains : List ℕ → Space X → Space X → Type
  | [], x, y => PLift (x = y)
  | k::ks, x, y => Σ z : Space X, PLift (x ≤ z ∧ dim p d z - dim p d x = k) × Chains ks z y

def localGreen (j : J) (k : ℕ) : Matrix (X j) (X j) ℤ := Matrix.of fun x y =>
  if d j * ((p j).r y - (p j).r x) = k then single (p j) x y else 0

def projection (j : J) :
    (w : List ℕ) → (Fin w.length → Phase d) → Matrix (X j) (X j) ℤ
  | [], _ => 1
  | k::w, f =>
    if (f 0).1 = j then localGreen p d j k * projection j w (Fin.tail f)
    else projection j w (Fin.tail f)

def orbit {K : Type} [Group K] [Fintype K] (s : K) : Finset K :=
  univ.image (fun h => h⁻¹*s*h)

def central {K : Type} [Group K] [Fintype K] (s : K) : Finset K :=
  univ.filter fun h => s*h = h*s

theorem main :
    (∀ {K : Type} [Group K] [Fintype K] (s : K) (f : K → ℤ),
      ∑ h, f (h⁻¹*s*h) = (central s).card * ∑ t ∈ orbit s, f t) ∧
    (∀ {P : Type} [PartialOrder P] [Fintype P] (p : Primary P) (x y : P),
      ∑ z, (if z ≤ y then single p x z else 0) =
        if x ≤ y then (p.r y : ℤ) - p.r x else 0) ∧
    (∀ n : ℕ, permSum n (fun _ => (1:ℤ)) = n.factorial) ∧
    ∀ {J : Type} [Fintype J] {X : J → Type} [∀ j, PartialOrder (X j)]
      [∀ j, Fintype (X j)] (p : ∀ j, Primary (X j)) (d : J → ℕ),
      (∀ j, 0 < d j) →
      (∀ w x y, green p d w x y =
        ∑ f : Fin w.length → Phase d, ∏ j, projection p d j w f (x j) (y j)) ∧
      (∀ blocks x y, fixed p d blocks x y = Nat.card (Chains p d blocks x y)) ∧
      ∀ blocks : List ℕ,
        raw p d blocks = (blocks.map Nat.factorial).prod • fixed p d blocks := by
  sorry

end
end OMA.S_mo_412593

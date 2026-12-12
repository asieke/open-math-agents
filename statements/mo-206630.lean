import Mathlib

/-!
# Uniform generation of symmetric plane partitions in a box

Source: https://mathoverflow.net/questions/206630
Background: C. Krattenthaler, An involution principle-free bijective
proof of Stanley's hook-content formula, DMTCS 3 (1998), and
Another involution principle-free bijective proof of Stanley's
hook-content formula, https://arxiv.org/abs/math/9807068
Credit: @asieke

Use the standard diagonal-slice (interlacing particle) coordinates.
A symmetric n by n by c box is one triangle of slices, starting at
the main diagonal and ending in the empty slice. Read each diagonal
in weakly increasing order, starting at its southeast end. Adding
0,1,...,d-1 to its d entries gives distinct occupied sites from
0 through m-1, with m=n+c. For consecutive rows X and Y, the two
plane partition inequalities are exactly X_i ≤ Y_i < X_{i+1} on
the ordered particles, written below in prefix counts as Strict.
The strict upper inequality forces the rightmost site of each
successive row one step farther left. Subtracting the offsets thus
recovers heights in [0,c]. Reflect for a symmetric box. An ordinary
square box just has an independent second triangle below the shared
main diagonal.

Write n=k+1. The bijection yields the recurrence
  S(n,c) S(n-1,c+1) = 2^(n-1) P(n,n,c)
for symmetric and ordinary counts. Both closed products are included.
The ordinary count follows by two passes of Pascal summation on
interlacing rows. The recurrence then yields the symmetric product
over 1 ≤ i ≤ j ≤ n
of (c+i+j-1)/(i+j-1). Indeed after pairing equal numerators the
ratio telescopes by columns, each j>1 contributing
(2j-2)/(j-1) = 2. This concerns uniform sampling at q=1.

The two maps meet at a pair with weakly interlaced boundary rows and
one bit per site occupied only on the smaller side. The first map
recolors the two overlaid triangles, retaining the total at every
site. The second is a local vertical-strip insertion through the
smaller triangle. It uses exactly k bits and moves each particle
by zero or one site. These operations and their inverses allow a
single uniform ordinary-box sample to be converted into two uniform
independent symmetric samples with no coupling time to estimate.
-/

namespace OMA.S_mo_206630
open Finset
open scoped Classical

abbrev Row (m : ℕ) := Fin m → Fin 2

variable {m n : ℕ}

def pre (x : Row m) (j : Fin (m+1)) :=
  ∑ i : Fin m, if i.val < j.val then (x i).val else 0

def mass (x : Row m) := pre x (Fin.last m)

def Strict (x y : Row m) : Prop :=
  mass x = mass y + 1 ∧ (∀ i, pre y i ≤ pre x i) ∧
    ∀ i : Fin m, pre x i.succ ≤ pre y i.castSucc + 1

def Weak (x y : Row m) : Prop :=
  mass x = mass y + 1 ∧ ∀ i, pre y i ≤ pre x i ∧ pre x i ≤ pre y i + 1

def Strip (x y : Row m) : Prop :=
  mass x = mass y ∧ (∀ i, pre y i ≤ pre x i) ∧
    ∀ i : Fin m, pre x i.castSucc ≤ pre y i.succ

def Triangle (p : Fin (n+1) → Row m) :=
  p (Fin.last n) = 0 ∧ ∀ i : Fin n, Strict (p i.castSucc) (p i.succ)

abbrev SymmBox (n m : ℕ) := {p : Fin (n+1) → Row m // Triangle p}

abbrev PairBox (k m : ℕ) := SymmBox (k+1) m × SymmBox k m

abbrev Ordinary (k m : ℕ) :=
  {p : PairBox k m // Strict (p.1.val 0) (p.2.val 0)}

abbrev Relaxed (k m : ℕ) :=
  {p : PairBox k m // Weak (p.1.val 0) (p.2.val 0)}

abbrev Marks (x y : Row m) :=
  {i : Fin m // (x i).val = 0 ∧ (y i).val = 1} → Bool

abbrev Decorated (k m : ℕ) :=
  Σ p : Relaxed k m, Marks (p.val.1.val 0) (p.val.2.val 0)

variable {k : ℕ}

def Overlay (p q : PairBox k m) :=
  ∀ (r : Fin (k+1)) (i : Fin m),
    (p.1.val r.castSucc i).val + (p.2.val r i).val =
      (q.1.val r.castSucc i).val + (q.2.val r i).val

def Insertion (p q : PairBox k m) :=
  p.1 = q.1 ∧ ∀ r, Strip (p.2.val r) (q.2.val r)

abbrev Seed (k m : ℕ) := Ordinary k m × (Fin k → Bool)

theorem main : ∀ k c : ℕ,
    let m := k+1+c
    ∃ (recolor : PairBox k m ≃ Decorated k m) (insert : Seed k m ≃ Decorated k m),
      (∀ p, Overlay p (recolor p).1.val) ∧
      (∀ s, Insertion s.1.val (insert s).1.val) ∧
      (∀ a : SymmBox (k+1) m,
        Fintype.card {s : Seed k m // (recolor.symm (insert s)).1 = a} =
          Fintype.card (SymmBox k m)) ∧
      Fintype.card (SymmBox (k+1) m) * Fintype.card (SymmBox k m) =
        Fintype.card (Ordinary k m) * 2^k ∧
      (Fintype.card (Ordinary k m) : ℚ) =
        ∏ i ∈ range (k+1), ∏ j ∈ range (k+1), (c+i+j+1:ℚ)/(i+j+1:ℚ) ∧
      (Fintype.card (SymmBox (k+1) m) : ℚ) =
        ∏ i ∈ range (k+1), ∏ j ∈ range (i+1), (c+i+j+1:ℚ)/(i+j+1:ℚ) := by
  sorry

end OMA.S_mo_206630

import Mathlib

/-!
# Staircase Schur products indexed by piles of Motzkin excursions

Source: https://mathoverflow.net/questions/198959
Background on path recoloring in Schur identities: Fulmek and Kleber,
Electronic J. Combin. 8 (2001), R16, and Fulmek, arXiv:0909.5334.
Credit: @asieke

The Schur side uses the horizontal-strip definition in m variables.
At time t take the diagram on the first t letters, with n rows
padded by zeros. Read row lengths from bottom to top, adding the
zero-based row number j. These strictly increasing particles start
at j. Adding a horizontal strip is the interlacing rule in Chain.
Ending at 2j gives the staircase Delta_n and ending at 2j+1 gives
Delta_(n+1). The total distance moved in one step is the number of
occurrences of the corresponding letter.

The indexing objects use a single triangular mesh on a rectangle.
Stack length-2n Motzkin excursions in descending order, from the tent
to the alternating excursion for the square, or to the flat one for
the adjacent product. Require the old height one position to the
right to exceed the new height by at most one. These three simple
boundary profiles use the spacing particular to the staircases.

Add the abscissa to each height and draw contours across every edge
where this sum changes parity. Each elementary triangle has zero or
two crossings, and joins the two when present. Only the terminal row
can have crossings on the boundary. Mark each contour disjoint from
that row with an independent bit. The exponent of a letter is the
area lost in the corresponding step. This gives both a bijection
preserving all exponents and identities over any commutative semiring.
-/

namespace OMA.S_mo_198959
open Finset
open scoped Classical

variable {m n : ℕ}

abbrev Particles (m n : ℕ) := Fin (m+1) → Fin n → Fin (2*n)

def Chain (b : Bool) (p : Particles m n) :=
  (∀ i, StrictMono (p i)) ∧
  (∀ a, (p 0 a).val = a.val) ∧
  (∀ a, (p (Fin.last m) a).val = 2*a.val + b.toNat) ∧
  (∀ (i : Fin m) a, p i.castSucc a ≤ p i.succ a) ∧
  ∀ (i : Fin m) a d, a < d → p i.succ a < p i.castSucc d

abbrev Stair (m n : ℕ) (b : Bool) := {p : Particles m n // Chain b p}

def boxes (p : Particles m n) (i : Fin m) :=
  ∑ a, ((p i.succ a).val - (p i.castSucc a).val)

abbrev Heights (m n : ℕ) := Fin (m+1) → Fin (2*n+1) → Fin (n+1)

def Pile (b : Bool) (h : Heights m n) :=
  (∀ i, (h i 0).val = 0 ∧ (h i (Fin.last (2*n))).val = 0) ∧
  (∀ j, (h 0 j).val = min j.val (2*n-j.val)) ∧
  (∀ j, (h (Fin.last m) j).val = if b then 0 else j.val % 2) ∧
  (∀ i (j : Fin (2*n)), (h i j.succ).val ≤ (h i j.castSucc).val + 1 ∧
    (h i j.castSucc).val ≤ (h i j.succ).val + 1) ∧
  (∀ (i : Fin m) j, h i.succ j ≤ h i.castSucc j) ∧
  ∀ (i : Fin m) (j : Fin (2*n)), (h i.castSucc j.succ).val ≤ (h i.succ j.castSucc).val + 1

abbrev Stack (m n : ℕ) (b : Bool) := {h : Heights m n // Pile b h}

def area (h : Heights m n) (i : Fin m) :=
  ∑ j, ((h i.castSucc j).val - (h i.succ j).val)

abbrev Edge (m n : ℕ) :=
  (Fin (m+1) × Fin (2*n)) ⊕ (Fin m × Fin (2*n+1)) ⊕ (Fin m × Fin (2*n))

def row (i : Fin (m+1)) (j : Fin (2*n)) : Edge m n := Sum.inl (i,j)
def side (i : Fin m) (j : Fin (2*n+1)) : Edge m n := Sum.inr (Sum.inl (i,j))
def diag (i : Fin m) (j : Fin (2*n)) : Edge m n := Sum.inr (Sum.inr (i,j))

abbrev HeightField (m n : ℕ) := Fin (m+1) → Fin (2*n+1) → ℕ

def lifted (h : Heights m n) : HeightField m n := fun i j => (h i j).val + j.val

def step (f : HeightField m n) : Edge m n → ℕ
  | .inl (i,j) => f i j.succ - f i j.castSucc
  | .inr (.inl (i,j)) => f i.castSucc j - f i.succ j
  | .inr (.inr (i,j)) => f i.castSucc j.succ - f i.succ j.castSucc

def face (i : Fin m) (j : Fin (2*n)) (upper : Bool) : Finset (Edge m n) :=
  if upper then {row i.castSucc j,side i j.castSucc,diag i j}
  else {row i.succ j,side i j.succ,diag i j}

def Join (h : Heights m n) (e f : Edge m n) :=
  step (lifted h) e = 1 ∧ step (lifted h) f = 1 ∧
    ∃ i j u, e ∈ face i j u ∧ f ∈ face i j u

noncomputable def contour (h : Heights m n) (e : Edge m n) : Finset (Edge m n) :=
  univ.filter (Relation.ReflTransGen (Join h) e)

noncomputable def loops (h : Heights m n) : Finset (Finset (Edge m n)) :=
  ((univ.filter (fun e => step (lifted h) e = 1)).image (contour h)).filter
    (fun C => ∀ j, row (Fin.last m) j ∉ C)

abbrev Model (m n : ℕ) (b : Bool) := Σ h : Stack m n b, (↥(loops h.val) → Bool)

noncomputable def schur {R : Type} [CommSemiring R] (x : Fin m → R) (n : ℕ) (b : Bool) :=
  ∑ p : Stair m n b, ∏ i, x i ^ boxes p.val i

theorem main : ∀ (m n : ℕ) (b : Bool),
    (∃ e : (Stair m n false × Stair m n b) ≃ Model m n b,
      ∀ p i, boxes p.1.val i + boxes p.2.val i = area (e p).1.val i) ∧
    ∀ (R : Type) [CommSemiring R] (x : Fin m → R),
      schur x n false * schur x n b =
        ∑ h : Stack m n b, (2:R) ^ (loops h.val).card * ∏ i, x i ^ area h.val i := by
  sorry

end OMA.S_mo_198959

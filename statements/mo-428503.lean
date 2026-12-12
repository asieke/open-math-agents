import Mathlib

/-!
# A crossing-partition model of monotone double Hurwitz factorizations

Source https://mathoverflow.net/questions/428503 (GGT)
Credit: @asieke

We answer the bijection question for arbitrary terminal cycle type and
every genus, including zero. A partition into pairs needs the endpoints
of repeated visits to a vertex separated. Use ports in cyclic order
(vertex increasing, then time decreasing), numbered from zero. Each time
has one two-element block. Its two vertices are distinct and the larger
vertices occur in weakly increasing order. All unused ports are omitted.

The terminal partition is read without multiplying permutations. Mark
any subset of chords that meets each crossing neighborhood evenly.
Give each vertex the parity of marked endpoints strictly before the
vertex. Two vertices are in the same block if they agree for every such
marking. The genus test says the binary crossing matrix has rank twice
the genus. Compare the Cohn–Lempel circuit-nullity equality. We also
recover the actual orbits, including all singletons, for the source's
product with repeated endpoints.

In particular genus zero corresponds exactly to noncrossing pairings.
For arbitrary genus we can instead repeatedly pivot away a crossing
pair, reaching an empty crossing graph in exactly g steps, regardless
of which crossings were chosen. In genus one, pick any crossing pair. The two lists of chords crossing
those two chords determine every crossing by the displayed pivot rule.
This gives an explicit link with genus zero at the level of the crossing
matrix, without requiring that the two transpositions be consecutive.
-/

namespace OMA.S_mo_428503

abbrev Bit := ZMod 2
abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Port (n r : ℕ) := Lex (Vertex n × (Fin r)ᵒᵈ)

variable {n r l : ℕ}

/-- The source's alphabet has size n+1. The number of transpositions is r. -/
structure Word (n r : ℕ) where
  a : Fin r → Vertex n
  b : Fin r → Vertex n
  lt : ∀ i, a i < b i
  mono : Monotone b

/-- The cycle (0 1 ... n) multiplied on the right in time order. -/
def Word.state (w : Word n r) : ℕ → Equiv.Perm (Vertex n)
  | 0 => finRotate (n+1)
  | k+1 => if h : k < r then
      w.state k * Equiv.swap (w.a ⟨k,h⟩) (w.b ⟨k,h⟩)
    else w.state k

/-- A partition with l parts of the indicated sizes. The labels of
the blocks only witness the shape and are not extra choices. -/
def Profile (μ : Fin l → ℕ) (R : Vertex n → Vertex n → Prop) : Prop :=
  ∃ p : Vertex n → Fin l, Function.Surjective p ∧
    (∀ u v, p u = p v ↔ R u v) ∧
    ∀ i, (Finset.univ.filter fun v => p v = i).card = μ i

/-- A two-element block at time i denotes the two ports (u,i) at its vertices. -/
structure Pairing (n r : ℕ) where
  block : Fin r → Finset (Vertex n)
  pair : ∀ i, (block i).card = 2
  mono : Monotone (fun i => (block i).max'
    (Finset.card_pos.mp (by rw [pair i]; decide)))

namespace Pairing

def left (D : Pairing n r) (i : Fin r) :=
  (D.block i).min' (Finset.card_pos.mp (by rw [D.pair]; decide))

def right (D : Pairing n r) (i : Fin r) :=
  (D.block i).max' (Finset.card_pos.mp (by rw [D.pair]; decide))

def port (v : Vertex n) (i : Fin r) : Port n r :=
  toLex (v, OrderDual.toDual i)

def first (D : Pairing n r) (i : Fin r) := port (D.left i) i
def last (D : Pairing n r) (i : Fin r) := port (D.right i) i

/-- Endpoints alternate in the refined circle. -/
def crossing (D : Pairing n r) (i j : Fin r) : Bit :=
  if (D.first i < D.first j ∧ D.first j < D.last i ∧ D.last i < D.last j) ∨
     (D.first j < D.first i ∧ D.first i < D.last j ∧ D.last j < D.last i)
  then 1 else 0

def Noncrossing (D : Pairing n r) : Prop := ∀ i j, D.crossing i j = 0

/-- Mark chords so that each chord crosses an even number of marked chords. -/
def EvenNeighbors (D : Pairing n r) (x : Fin r → Bit) : Prop :=
  ∀ i, ∑ j, D.crossing i j * x j = 0

def parity (D : Pairing n r) (x : Fin r → Bit) (v : Vertex n) : Bit :=
  ∑ j, if D.left j < v ∧ v ≤ D.right j then x j else 0

def Together (D : Pairing n r) (u v : Vertex n) : Prop :=
  ∀ x, D.EvenNeighbors x → D.parity x u = D.parity x v

def RankTest (D : Pairing n r) (g : ℕ) : Prop :=
  Nat.card {x // D.EvenNeighbors x} * 2 ^ (2*g) = 2 ^ r

/-- Pivot on a crossing. Its two rows and columns disappear (become zero).
Elsewhere toggle the crossing for i,j precisely when their two nonzero
binary incidence vectors against the chosen pair are different. -/
def pivot (A : Fin r → Fin r → Bit) (p q i j : Fin r) : Bit :=
  A i j + (A i p * A q j + A i q * A p j)

/-- Every sequence of crossing pivots finishes at the empty crossing
graph after exactly g steps, with no choices left at that time. -/
def Peels (A : Fin r → Fin r → Bit) : ℕ → Prop
  | 0 => ∀ i j, A i j = 0
  | g+1 => (∃ p q, A p q = 1) ∧ ∀ p q, A p q = 1 → Peels (pivot A p q) g

def OneHandle (D : Pairing n r) : Prop :=
  ¬ D.Noncrossing ∧ ∀ p q, D.crossing p q = 1 → ∀ i j,
    D.crossing i j =
      D.crossing i p * D.crossing q j + D.crossing i q * D.crossing p j

end Pairing

/-- The correspondence works simultaneously for all prescribed types and genera.
The source's r = 2g - 1 + length μ is written without truncated subtraction. -/
theorem main : ∀ n r : ℕ,
    ∃ e : Word n r ≃ Pairing n r,
      (∀ w i, (e w).block i = {w.a i, w.b i}) ∧
      (∀ w u v, (w.state r).SameCycle u v ↔ (e w).Together u v) ∧
      (∀ D : Pairing n r, D.RankTest 0 ↔ D.Noncrossing) ∧
      (∀ (D : Pairing n r) g, D.RankTest g ↔ Pairing.Peels D.crossing g) ∧
      (∀ D : Pairing n r, D.RankTest 1 → D.OneHandle) ∧
      ∀ (g l : ℕ) (μ : Fin l → ℕ), r + 1 = 2*g + l →
        ∀ w, Profile μ (w.state r).SameCycle ↔
          Profile μ (e w).Together ∧ (e w).RankTest g := by
  sorry

end OMA.S_mo_428503

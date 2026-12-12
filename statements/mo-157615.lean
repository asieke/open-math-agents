import Mathlib

/-!
# Inversion analogues for alternating permutations

Source: https://mathoverflow.net/questions/157615
Background: R. P. Stanley, Alternating permutations and symmetric
functions, J. Combin. Theory Ser. A 114 (2007), 436–460, on
Foulkes' staircase ribbon and the alternating classes.
Credit: @asieke

Positions and letters are numbered from zero. A descent is recorded
by the cut size, so the usual down-up permutations have odd descents.
The Boolean true requests this convention, false its reverse. An
optional second Boolean prescribes the pattern of the inverse.

Use one transfer matrix on subsets of letters with a last-letter
register. Its dimension is at most (n+1) 2^n and a row has at most
n possible moves. No permutation or cycle data occur in the matrix.
The local checks enforce descents, inverse descents and preservation
of the blocks of a set partition. Partition-lattice inversion then
extracts every specified cycle type, even with both zigzags prescribed.
A type records at k the number of letters lying in k-cycles, so
multiplicities are recovered by dividing by k for positive k.

Also deform the Foulkes character as a polynomial class function
with rational coefficients. In the Young-subgroup expansion of the
ribbon, multiply each permutation character by the inversion polynomial
of its shuffles divided by the number of shuffles. Equivalently use
the fraction of conjugators landing in the subgroup times the
unnormalized shuffle polynomial. The Boolean lattice Möbius coefficient
is the usual ribbon sign. This specializes to the ribbon character at
q=1 and to the inversion enumerator at the identity. No assertion of
an honest graded module is needed. Rational q is arbitrary.
-/

namespace OMA.S_mo_157615
open Finset Equiv IncidenceAlgebra
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

def cuts (n : ℕ) (b : Bool) :=
  (range n).filter fun t => 0 < t ∧ t % 2 = b.toNat

def desc (p : Sym n) :=
  (range n).filter fun t => ∃ i j : Fin n, i.val+1=t ∧ j.val=t ∧ p j < p i

def invs (p : Sym n) :=
  ∑ j : Fin n, (univ.filter (fun i => i < j ∧ p j < p i)).card

def Pattern (p : Sym n) (b : Bool) (d : Option Bool) :=
  desc p = cuts n b ∧ ∀ a, d = some a → desc p.symm = cuts n a

abbrev Register (n : ℕ) := Finset (Fin n) × Option (Fin n)

def ok (s : Setoid (Fin n)) (U : Finset ℕ) (exactly : Bool) (d : Option Bool)
    (r : Register n) (x : Fin n) : Prop :=
  x ∉ r.1 ∧
  (∀ i : Fin n, i.val = r.1.card → s i x) ∧
  (∀ y, r.2 = some y → (x < y → r.1.card ∈ U) ∧
    (exactly = true → r.1.card ∈ U → x < y)) ∧
  ∀ b, d = some b → ∀ y : Fin n, y.val+1=x.val → (y ∉ r.1 ↔ x.val%2 = b.toNat)

def advance (r : Register n) (x : Fin n) : Register n := (insert x r.1, some x)

def gap (r : Register n) (x : Fin n) := (r.1.filter (fun y => x < y)).card

def kernel (s : Setoid (Fin n)) (U : Finset ℕ) (exactly : Bool) (d : Option Bool) (q : ℚ) :
    Matrix (Register n) (Register n) ℚ :=
  Matrix.of fun r t => ∑ x : Fin n,
    if ok s U exactly d r x ∧ advance r x = t then q ^ gap r x else 0

def transfer (s : Setoid (Fin n)) (U : Finset ℕ) (exactly : Bool) (d : Option Bool) (q : ℚ) :=
  ∑ r, (kernel s U exactly d q ^ n) (∅,none) r

def profile (s : Setoid (Fin n)) (k : ℕ) :=
  (univ.filter (fun i : Fin n => (univ.filter (fun j => s i j)).card = k)).card

abbrev orbit (p : Sym n) := Equiv.Perm.SameCycle.setoid p

abbrev partitionType (n : ℕ) : Fintype (Setoid (Fin n)) :=
  Fintype.ofInjective (fun s => s.r) (fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))

local instance (n : ℕ) : Fintype (Setoid (Fin n)) := partitionType n
local instance (n : ℕ) : LocallyFiniteOrder (Setoid (Fin n)) := Fintype.toLocallyFiniteOrder

def typeSum (n : ℕ) (b : Bool) (d : Option Bool) (q : ℚ) (L : ℕ → ℕ) :=
  ∑ s : Setoid (Fin n) with profile s = L, ∑ t ∈ Iic s,
    mu ℚ t s * transfer t (cuts n b) true d q

def Young (S : Finset ℕ) (p : Sym n) := ∀ t ∈ S, ∀ i, (p i).val < t ↔ i.val < t

def conjugators (S : Finset ℕ) (p : Sym n) :=
  (univ.filter (fun g : Sym n => Young S (g⁻¹ * p * g))).card

def foulkes (p : Sym n) :=
  ∑ S ∈ Iic (cuts n true), mu ℚ S (cuts n true) *
    ((conjugators S p : ℚ) / (univ.filter (Young (n:=n) S)).card)

def graded (p : Sym n) (q : ℚ) :=
  ∑ S ∈ Iic (cuts n true), mu ℚ S (cuts n true) *
    (((conjugators S p : ℚ) / Fintype.card (Sym n)) * transfer (n:=n) ⊤ S false none q)

theorem main : ∀ (n : ℕ) (q : ℚ),
    (∀ b d, (∑ p : Sym n with Pattern p b d, q ^ invs p) =
      transfer (n:=n) ⊤ (cuts n b) true d q) ∧
    (∀ b d L, (∑ p : Sym n with Pattern p b d ∧ profile (orbit p) = L, q ^ invs p) =
      typeSum n b d q L) ∧
    (∀ p g : Sym n, graded (g * p * g⁻¹) q = graded p q) ∧
    (∀ p : Sym n, graded p 1 = foulkes p) ∧
    graded (1 : Sym n) q = ∑ p : Sym n with Pattern p true none, q ^ invs p := by
  sorry

end
end OMA.S_mo_157615

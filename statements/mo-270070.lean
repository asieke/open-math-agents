import Mathlib

/-!
# Sections for permutation polytopes, polygon dissections and partitions

Source: https://mathoverflow.net/questions/270070 (Tom Copeland)
Credit: @asieke

We supply a geometric structure for the question, including its ancillary question.
Take a finite linearly ordered ground set S. Use the cone of nonnegative weights
on clades of S whose positive clades are laminar. Add the common height of each
pair of clades as a coordinate. The lift is linear on each cone of the subdivision
by the order of the weights. The original weights are its diagonal. Thus the
sections below use ordinary linear equations, with affine leaf masses for partitions.

We represent the two polytopes by their dual face complexes, as in the standard
tubing model of Carr and Devadoss (graph associahedra of the complete graph
and path). The closure relations of the strata recover face incidence. For partitions,
coordinatewise comparison of pair masses recovers refinement. The empty tubing
stands for the entire polytope. For S empty we use the empty family convention.

The earlier answer on MathOverflow uses cube truncations for the first two
objects. Here the same cone also contains the noncrossing partition section.
Moreover the first section itself gives a complex for inversion in two ways.
We give the signed face weights explicitly over any characteristic-zero field.
Write the input for composition as X f(X) with f(0) nonzero, and for multiplication
as f(X). Factorials convert between ordinary and divided-power coordinates.
-/

namespace OMA.S_mo_270070

open Finset PowerSeries
open scoped Classical

abbrev Clade := Finset ℕ
abbrev Family := Finset Clade
abbrev Point := Clade → Clade → ℝ

/-- The lifted cone of laminar weights. Only the coordinates indexed by pairs
of subsets of S can be nonzero. -/
def Fan (S : Clade) (z : Point) : Prop :=
  (∀ A, 0 ≤ z A A) ∧
  (∀ A, 0 < z A A → A.Nonempty ∧ A ⊆ S) ∧
  (∀ A B, z A B = min (z A A) (z B B)) ∧
  ∀ A B, 0 < z A B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Stratum (S : Clade) (F : Family) (z : Point) : Prop :=
  Fan S z ∧ ∀ A, A ∈ F ↔ 0 < z A A

def IntervalIn (S A : Clade) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ S, a < c → c < b → c ∈ A

def Alternating (A B : Clade) : Prop :=
  A ≠ B ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a < b ∧ b < c ∧ c < d

/-- Kill all simultaneous positive heights of disjoint clades. -/
def First (S : Clade) (z : Point) : Prop :=
  z S S = 0 ∧ ∀ A B, Disjoint A B → z A B = 0

/-- Keep intervals, and forbid joining adjacent disjoint intervals. -/
def Second (S : Clade) (z : Point) : Prop :=
  z S S = 0 ∧ (∀ A, ¬ IntervalIn S A → z A A = 0) ∧
  ∀ A B, Disjoint A B → IntervalIn S (A ∪ B) → z A B = 0

/-- Impose unit leaf masses, remove nested pairs, and forbid crossings. -/
def Third (S : Clade) (z : Point) : Prop :=
  (∀ i ∈ S, ∑ A ∈ S.powerset with i ∈ A, z A A = 1) ∧
  (∀ A B, A ≠ B → A ⊆ B → z A B = 0) ∧
  ∀ A B, Alternating A B → z A B = 0

def Proper (S : Clade) (F : Family) : Prop :=
  ∀ A ∈ F, A.Nonempty ∧ A ⊂ S

def TotallyNested (F : Family) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A

/-- The dual face complex of the permutohedron. -/
def PermFace (S : Clade) (F : Family) : Prop :=
  Proper S F ∧ TotallyNested F

/-- The dual face complex of the associahedron. -/
def AssocFace (S : Clade) (F : Family) : Prop :=
  Proper S F ∧ (∀ A ∈ F, IntervalIn S A) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨
    (Disjoint A B ∧ ¬ IntervalIn S (A ∪ B))

def NC (S : Clade) (F : Family) : Prop :=
  (∀ A ∈ F, A.Nonempty ∧ A ⊆ S) ∧
  (∀ i ∈ S, ∃ A ∈ F, i ∈ A) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
  ∀ A ∈ F, ∀ B ∈ F, ¬ Alternating A B

/-- Adjoin the endpoints to each face of the first section. -/
noncomputable def flags (S : Clade) : Finset Family :=
  S.powerset.powerset.filter fun F => ∅ ∈ F ∧ S ∈ F ∧ TotallyNested F

def predecessorSize (F : Family) (B : Clade) : ℕ :=
  (F.filter fun A => A ⊂ B).sup card

variable {R : Type} [Field R]

/-- Use one local weight per step from size k to size n.
The binomial denominator shares that weight among the possible k-subsets. -/
noncomputable def step (d : ℕ) (rows : ℕ → PowerSeries R) (n k : ℕ) : R :=
  -(((n + d).factorial : R) * coeff (n - k) (rows k)) /
    (((k + d).factorial : R) * (n.choose k : R) * constantCoeff (rows n))

noncomputable def weight (w : ℕ → ℕ → R) (F : Family) : R :=
  ∏ B ∈ F.erase ∅, w B.card (predecessorSize F B)

noncomputable def series (d : ℕ) (rows : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    (∑ F ∈ flags (range n), weight (step d rows) F) /
      (constantCoeff (rows 0) * ((n + d).factorial : R))

theorem main :
    (∀ S F, ((∃ z, Stratum S F z ∧ First S z) ↔ PermFace S F) ∧
      ((∃ z, Stratum S F z ∧ Second S z) ↔ AssocFace S F) ∧
      ((∃ z, Stratum S F z ∧ Third S z) ↔ NC S F) ∧
      (∀ z z', Stratum S F z → Third S z → Stratum S F z' → Third S z' → z = z')) ∧
    (∀ S F G z u (P : Point → Prop), (P = First S ∨ P = Second S) →
      Stratum S F z → Stratum S G u → P u →
      (z ∈ closure {v | Stratum S G v ∧ P v} ↔ F ⊆ G)) ∧
    (∀ S F G z u, Stratum S F z → Third S z → Stratum S G u → Third S u →
      ((∀ A ∈ F, ∃ B ∈ G, A ⊆ B) ↔
        ∀ i ∈ S, ∀ j ∈ S, (∑ B ∈ S.powerset with i ∈ B ∧ j ∈ B, z B B) ≤
          ∑ B ∈ S.powerset with i ∈ B ∧ j ∈ B, u B B)) ∧
    (∀ S, (flags S : Set Family) =
      (fun F => insert ∅ (insert S F)) '' {F | ∃ z, Stratum S F z ∧ First S z}) ∧
    ∀ (K : Type) [Field K] [CharZero K] (f : PowerSeries K), constantCoeff f ≠ 0 →
      let r : PowerSeries K := (X : PowerSeries K) * series 1 (fun k => f ^ (k + 1))
      ((X : PowerSeries K) * f).subst r = (X : PowerSeries K) ∧
        r.subst ((X : PowerSeries K) * f) = (X : PowerSeries K) ∧
        series 0 (fun _ => f) * f = 1 := by
  sorry

end OMA.S_mo_270070

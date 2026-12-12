import Mathlib

/-!
# A least direction in the square lattice

Source https://mathoverflow.net/questions/218868 by Garabed Gulbenkian,
CC BY-SA. The question asks for a particular geometric extremum with
a definition using no concepts from computability theory. The modified
universal covering problem in the question is an illustration.

Work in the nonnegative integer orthant in every finite dimension.
At depth zero take the following sections by planes and quadratic
surfaces, allowing repeated indices. At each step retain old sets and
allow intersection, complement, and projection along a coordinate.
A plane set determines a supporting ray by taking the supremum of
slopes of its lattice points in the first octant (zero if empty).
Avoid the open interval about each such slope of radius

  2^(-k-4) / (1 + number of distinct plane sets at depth k).

Take the least remaining slope in [0,1]. The definition is invariant
under reordering or repeating descriptions of the same set. Even the
whole set of surviving slopes has positive length and contains no
computable real, even if convergence with no effective rate is allowed.
-/

namespace OMA.S_mo_218868

open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Locus (ι : Type) := (ι → ℕ) → Prop

def basic (ι : Type) : Set (Locus ι) :=
  Set.range (fun i v => v i = 0) ∪ Set.range (fun i v => v i = 1) ∪
  Set.range (fun ij : ι × ι => fun v => v ij.1 = v ij.2) ∪
  Set.range (fun ij : ι × ι => fun v => v ij.1 < v ij.2) ∪
  Set.range (fun ijk : ι × ι × ι => fun v => v ijk.1 + v ijk.2.1 = v ijk.2.2) ∪
  Set.range (fun ijk : ι × ι × ι => fun v => v ijk.1 * v ijk.2.1 = v ijk.2.2)

def extend {ι : Type} (v : ι → ℕ) (t : ℕ) : Option ι → ℕ
  | none => t
  | some i => v i

def project {ι : Type} (S : Locus (Option ι)) : Locus ι :=
  fun v => ∃ t : ℕ, S (extend v t)

def regions (ι : Type) : ℕ → Set (Locus ι)
  | 0 => basic ι
  | k+1 =>
    regions ι k ∪ (fun A v => ¬ A v) '' regions ι k ∪
      Set.image2 (fun A B v => A v ∧ B v) (regions ι k) (regions ι k) ∪
      project '' regions (Option ι) k

def tangent (S : Locus Bool) : ℝ :=
  sSup {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ ∃ v : Bool → ℕ,
    S v ∧ 0 < v false ∧ r * v false = v true}

def margin (k : ℕ) : ℝ :=
  (1/2:ℝ)^(k+4) / ((regions Bool k).ncard + 1)

def surviving : Set ℝ :=
  {x ∈ Icc (0:ℝ) 1 | ∀ k : ℕ, ∀ S ∈ regions Bool k, margin k ≤ |x-tangent S|}

def firstSlope : ℝ := sInf surviving

/-- A computable rational approximation at each requested precision.
The numerator is given as a difference to allow either sign. -/
def Approximable (x : ℝ) : Prop :=
  ∃ a b d : ℕ → ℕ, Computable a ∧ Computable b ∧ Computable d ∧
    ∀ k : ℕ, 0 < d k ∧ |x - ((a k:ℝ)-b k)/d k| ≤ 1/((k:ℝ)+1)

/-- Allow an arbitrary convergent computable sequence of rationals. -/
def LimitApproximable (x : ℝ) : Prop :=
  ∃ a b d : ℕ → ℕ, Computable a ∧ Computable b ∧ Computable d ∧
    (∀ k, 0 < d k) ∧ Filter.Tendsto (fun k => ((a k:ℝ)-b k)/d k) Filter.atTop (nhds x)

theorem main :
    IsLeast surviving firstSlope ∧ (3/4 : ℝ≥0∞) ≤ volume surviving ∧
    (∀ x ∈ surviving, ¬LimitApproximable x) ∧ ¬Approximable firstSlope := by
  sorry

end
end OMA.S_mo_218868

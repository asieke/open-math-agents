import Mathlib

/-!
# Exact optimization of stereographic convex hull volume

Source https://mathoverflow.net/questions/258067 (Manfred Weis)

Normalize the sphere to radius one about zero and put d = n + 1. The pole s
must avoid the finite input P. The actual projected point on the opposite
tangent plane is s + 2 y, where y is the ray below. Thus the hull of the y's
lies in the plane with dot product -1 against s. Use the unit-height pyramid
formula for its (d-1)-volume, multiplying the d-dimensional Lebesgue volume
of the pyramid by d. The factor 2^(d-1) undoes the scaling.

The algorithm reduces this geometric objective to a finite system of real
polynomial tests. Use exact real quantifier elimination with sample points
to find the smallest feasible t, then solve at this t requiring all h_i > 0
and read off s. For algebraic input this gives algebraic output. This is a
reduction to real algebraic computation, with no efficiency claim.

The finite tests use regular triangulations of the rays x_i. Columns in a
d-set B form a candidate simplex. Cramer's rule tests whether B is a strict
lower facet after assigning heights w. It suffices to try integer heights
between 0 and the number of possible basis and point pairs. The inequalities
use absolute values, which can of course be split by sign.

We prove the exact epigraph test at valid poles and the existence of an
attained least threshold. Allowing zero h_i in the lifted search makes it
closed. The tangent equation is essential for removing such boundary
solutions afterwards. No empty-hemisphere assumption is made.
-/

namespace OMA.S_mo_258067
open MeasureTheory Matrix
noncomputable section

abbrev V (d : ℕ) := Fin d → ℝ
abbrev Rays (d m : ℕ) := Fin m → V d
abbrev Block (d m : ℕ) := {B : Finset (Fin m) // B.card = d}

variable {d m : ℕ}

def spherePoint (s : V d) := s ⬝ᵥ s = 1
def valid (P : Rays d m) (s : V d) := spherePoint s ∧ ∀ i, P i ≠ s

def ray (s p : V d) := (1 - s ⬝ᵥ p)⁻¹ • (p - s)

def hullVolume (P : Rays d m) (s : V d) : ℝ :=
  (d : ℝ) * 2 ^ (d - 1) *
    volume.real (convexHull ℝ (insert (0 : V d) (Set.range fun i => ray s (P i))))

def volumeUnit (d : ℕ) : ℝ :=
  (d : ℝ) * 2 ^ (d - 1) *
    volume.real {a : V d | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1}

def liftOK (P : Rays d m) (s : V d) (x : Rays d m) (h : V m) : Prop :=
  spherePoint s ∧ ∀ i, spherePoint (x i) ∧ 0 ≤ h i ∧
    P i - s = (2 * h i) • x i ∧ s ⬝ᵥ x i = -h i

def orderBlock (B : Block d m) : Fin d ≃ ↥B.val :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥B.val = d by simpa using B.property)).symm

def idx (B : Block d m) (k : Fin d) : Fin m := (orderBlock B k).val
def cols (x : Rays d m) (B : Block d m) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => x (idx B k) i

def margin (x : Rays d m) (w : V m) (B : Block d m) (j : Fin m) : ℝ :=
  let A := cols x B
  A.det * (A.det * w j - ∑ k, A.cramer (x j) k * w (idx B k))

def eligible (x : Rays d m) (w : V m) (B : Block d m) : Prop :=
  (cols x B).det ≠ 0 ∧ ∀ j ∉ B.val, 0 < margin x w B j

abbrev width (d m : ℕ) := Fintype.card (Block d m) * m + 1
abbrev Grid (d m : ℕ) := Fin m → Fin (width d m)
def weights (g : Grid d m) : V m := fun j => (g j).val

def mass (x : Rays d m) (h : V m) (B : Block d m) : ℝ :=
  |(cols x B).det| * ∏ i ∈ B.valᶜ, h i

/-- Check the sum of eligible masses. Testing all subfamilies is equivalent
because masses are nonnegative, and displays the closed implications. -/
def checks (x : Rays d m) (h : V m) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (g : Grid d m) (F : Finset (Block d m)),
    (∀ B ∈ F, eligible x (weights g) B) → ∑ B ∈ F, mass x h B ≤ t * ∏ i, h i

def feasible (P : Rays d m) (t : ℝ) :=
  ∃ (s : V d) (x : Rays d m) (h : V m), liftOK P s x h ∧ checks x h t

def output (P : Rays d m) (t : ℝ) (s : V d) :=
  ∃ (x : Rays d m) (h : V m), liftOK P s x h ∧ (∀ i, 0 < h i) ∧ checks x h t

theorem main :
    ∀ (d m : ℕ), 2 ≤ d → ∀ P : Rays d m, Function.Injective P →
      (∀ i, spherePoint (P i)) →
      0 < volumeUnit d ∧
      (∀ (s : V d) (t : ℝ), output P t s ↔ valid P s ∧ hullVolume P s ≤ t * volumeUnit d) ∧
      (∀ t : ℝ, feasible P t ↔ ∃ s, output P t s) ∧
      (∃ t : ℝ, IsLeast {r | feasible P r} t ∧
        ∃ s, output P t s ∧ hullVolume P s = t * volumeUnit d ∧
          ∀ q, valid P q → hullVolume P s ≤ hullVolume P q) := by
  sorry

end
end OMA.S_mo_258067

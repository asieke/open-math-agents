import Mathlib

/-!
# Outer perimeters of planar Brillouin zones

Source https://mathoverflow.net/questions/222101 (Alexey Ustinov)
Definitions https://mathoverflow.net/questions/221636

We answer the question about asymptotics of the outer perimeter.
For any planar lattice we give a cumulative estimate with a linear
remainder and the resulting limit for the mean over a short window, normalized
by the equal-area circumference at its starting index.
This does not assert convergence of individual distortions or address
the separate angular equidistribution questions.

Identify the Euclidean plane with ℂ. The union of the first j+1 zones consists
of points with at most j sites strictly closer than 0. Measure its
topological boundary along the perpendicular bisectors of 0 and w. The parameter t is signed arclength from w/2.
Intersections of distinct bisectors are isolated on each pair of lines
and do not affect length.
-/

open MeasureTheory Filter Real
open scoped ENNReal Topology
namespace OMA.S_mo_222101
noncomputable section

def bisector (w : ℂ) (t : ℝ) : ℂ :=
  w * ((2:ℂ)⁻¹ + Complex.I * ((t / ‖w‖ : ℝ) : ℂ))

def closer (L : Submodule ℤ ℂ) (z : ℂ) :=
  {w : L | dist (w:ℂ) z < ‖z‖}.ncard

def domain (L : Submodule ℤ ℂ) (j : ℕ) := {z | closer L z ≤ j}

def arc (L : Submodule ℤ ℂ) (j : ℕ) (w : L) :=
  {t : ℝ | w ≠ 0 ∧ bisector w t ∈ frontier (domain L j)}

/-- The outer perimeter of zone number j+1. -/
def outer (L : Submodule ℤ ℂ) (j : ℕ) : ℝ≥0∞ := ∑' w : L, volume (arc L j w)

def total (L : Submodule ℤ ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (outer L j).toReal

/-- The equal-area disk for n zones has radius scale L times √n. -/
def scale (L : Submodule ℤ ℂ) := √(ZLattice.covolume L / π)

theorem main : ∀ (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L],
    (∀ j, outer L j < ⊤) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |total L n - 16/3 * scale L * n * √(n:ℝ)| ≤ C * n) ∧
    (∀ h : ℕ → ℕ,
      Tendsto (fun n : ℕ => √(n:ℝ) / h n) atTop (𝓝 0) →
      Tendsto (fun n => (h n:ℝ) / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < h n) →
      Tendsto (fun n => (total L (n+h n) - total L n) /
        ((h n:ℝ) * (2 * π * scale L * √(n:ℝ)))) atTop (𝓝 (4/π))) := by
  sorry

end
end OMA.S_mo_222101

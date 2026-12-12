import Mathlib

/-!
# The perimeter infimum for disks containing a prescribed point

Source: https://mathoverflow.net/questions/303403 by m3tro
Credit: @asieke

Write A=πr². For smooth disks containing Q on a smooth surface we get

  inf P² = 4πA − K(Q)A² − |∇K(Q)|A²√(A/π) + O(A³).

The third term reflects that the center can move almost a full radius
up the curvature gradient. There is no requirement that a minimizing
smooth disk exist. One may also require Q in the interior, by taking
the trial center a little closer than the trial radius. An infimum of
squared lengths is the square of the infimum of nonnegative lengths.

Here is the geometric dictionary for the comparison formulation. Surface
holds the distance, the point Q, Gaussian curvature K and its gradient
norm at Q, disk family, area, total Gaussian curvature and perimeter.
Area and total curvature need only be evaluated on bounded measurable
sets in a local chart for the comparisons, recorded in regular. AtScale lists geometric
inputs in place of developing the classical surface comparison theorems.
All constants can be increased by shrinking the range of r. The theorem
works directly from these inputs and allows jumps of parallel lengths.

* The ball estimates are ordinary normal-coordinate Taylor bounds,
  uniform on a compact neighborhood. The linear term in K integrates
  to zero in Euclidean measure on a centered ball, and the area density
  differs from 1 by O(r²). On the part missing from a ball one only
  uses oscillation O(r). The trial ball of area A has radius r+O(r³)
  and the Bertrand–Diguet–Puiseux perimeter expansion in the question,
  uniformly with an O(r⁶) remainder in the squared formula. Taylor
  along a gradient geodesic supplies the direction condition, using
  the constant center when the gradient vanishes.
* For any competitor no longer than the trial ball, take an enclosing
  ball with radius R ≤ r + O(r²). Indeed a boundary point lies within
  2r of Q by the area bound. The whole boundary then lies in an O(r)
  normal ball by length. The disk cannot contain the exterior annulus
  of a sufficiently large such ball, by area, so is localized too.
  In normal coordinates its Euclidean area is πr²+O(r⁴) and perimeter
  at most 2πr+O(r³). For the planar convex hull use the Bonnesen
  circumradius inequality πR₀²−L R₀+area ≤ 0. The hull increases area
  and does not increase perimeter, giving R₀ ≤ r+O(r²). The metric
  distortion factor 1+O(r²) preserves the stated estimate.
* S(t) is the inner parallel at depth t, up to extinction T. It lies
  in the concentric ball of radius R−t, by continuing a radial segment.
  The length p(t) of its fronts can be taken right continuous, with
  p(0)=P. The Fiala–Hartman parallel inequality is used in interval
  form. Every surviving component has no holes since the original
  disk has none and every removed point connects to the boundary.
  Thus total Euler characteristic is at least 1. The total curvature
  of any parallel is O(r²), so p decreases. Coarea gives the area
  difference estimate and integration of p(t) ≤ P−(2π−O(r²))t gives
  the elementary area lower bound below. For a single uniform C in
  these estimates the cutoff in parallels is fixed independently
  of C and implies P ≤ 2πr+O(r³).

Background: R. Osserman, The isoperimetric inequality, Bull. AMS 84
(1978), §§2 and 4. P. Hartman, Geodesic parallel coordinates in the
large, Amer. J. Math. 86 (1964). The source comments suggest comparison
with constant curvature near Q. The proof here compares the integrated
curvature on every parallel with that of its moving enclosing ball,
retaining the first-gradient correction.
-/

namespace OMA.S_mo_303403

open Set Filter Real Metric
open scoped Topology

structure Surface (X : Type) where
  Q : X
  K : X → ℝ
  g : ℝ
  disk : Set (Set X)
  regular : Set (Set X)
  area : Set X → ℝ
  total : Set X → ℝ
  length : Set X → ℝ

variable {X : Type} [MetricSpace X]

noncomputable def A (r : ℝ) := π*r^2

def Candidates (G : Surface X) (r : ℝ) :=
  {D | D ∈ G.disk ∧ G.Q ∈ D ∧ G.area D = A r}

noncomputable def profile (G : Surface X) (r : ℝ) :=
  sInf ((fun D => (G.length D)^2) '' Candidates G r)

noncomputable def model (G : Surface X) (r : ℝ) :=
  4*π*A r - (G.K G.Q + G.g*r)*(A r)^2

structure Fronts (G : Surface X) (C r P : ℝ) where
  center : X
  R : ℝ
  T : ℝ
  S : ℝ → Set X
  p : ℝ → ℝ
  near : dist G.Q center ≤ R
  radius : R ≤ r + C*r^2
  small : R ≤ 2*r
  height : T ∈ Ioc 0 R
  inBall : ∀ s ∈ Icc 0 T, S s ⊆ closedBall center (R-s)
  regular : ∀ s ∈ Icc 0 T, S s ∈ G.regular
  initial : G.area (S 0) = A r
  first : p 0 = P
  extinct : G.area (S T) = 0
  positive : ∀ s ∈ Icc 0 T, 0 ≤ p s
  decreasing : AntitoneOn p (Icc 0 T)
  nested : AntitoneOn (fun s => G.area (S s)) (Icc 0 T)
  coarea : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, G.area (S s) - G.area (S t) ≤ p s * (t-s)
  inner : ∀ s ∈ Icc 0 T, π*(r-s)^2 - C*r^4 ≤ G.area (S s)
  fiala : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, ∀ m : ℝ,
    (∀ u ∈ Icc s t, G.total (S u) ≤ m) → (2*π-m)*(t-s) ≤ p s - p t

structure AtScale (G : Surface X) (C r : ℝ) : Prop where
  direction : ∀ t ∈ Icc (0:ℝ) r, ∃ x, dist G.Q x ≤ t ∧ G.K G.Q + G.g*t - C*r^2 ≤ G.K x
  upper : ∀ x, dist G.Q x ≤ 2*r → G.K x ≤ G.K G.Q + G.g * dist G.Q x + C*r^2
  ball : ∀ x, dist G.Q x ≤ 2*r → ∀ ρ ∈ Icc (0:ℝ) (2*r),
    G.area (closedBall x ρ) ≤ π*ρ^2 + C*r^4 ∧
    G.total (closedBall x ρ) ≤ G.K x * G.area (closedBall x ρ) + C*r^4
  missing : ∀ x, dist G.Q x ≤ 2*r → ∀ ρ ∈ Icc (0:ℝ) (2*r),
    ∀ S ∈ G.regular, S ⊆ closedBall x ρ → G.area S ≤ G.area (closedBall x ρ) ∧
    (G.K x-C*r)*(G.area (closedBall x ρ)-G.area S) ≤
      G.total (closedBall x ρ)-G.total S
  trial : ∀ x, dist G.Q x ≤ r-C*r^3 →
    ∃ ρ ∈ Icc (0:ℝ) (2*r), closedBall x ρ ∈ Candidates G r ∧
      (G.length (closedBall x ρ))^2 ≤ 4*π*A r - G.K x*(A r)^2 + C*r^6
  parallels : ∀ D ∈ Candidates G r, (G.length D)^2 ≤ 4*π*A r - G.K G.Q*(A r)^2 + r^4 →
    Nonempty (Fronts G C r (G.length D))

def LocalLaws (G : Surface X) :=
  0 ≤ G.g ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), AtScale G C r

theorem main :
    (∀ (X : Type) [MetricSpace X] (G : Surface X), LocalLaws G →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), |profile G r - model G r| ≤ B*r^6) ∧
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (G : Surface X) (H : Surface Y),
      LocalLaws G → LocalLaws H → G.K G.Q < H.K H.Q →
        ∀ᶠ r in 𝓝[>] (0:ℝ), profile H r < profile G r) := by
  sorry

end OMA.S_mo_303403

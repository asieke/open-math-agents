import Mathlib

/-!
# How close can a chart be to an isometry on a small ball?

Source: https://mathoverflow.net/questions/466297 by Kacper Kurowski
Credit: @asieke

We use the maximum relative error δ in squared distances. Thus the
distance ratios are between √(1−δ) and √(1+δ). We prove finite-radius
bounds and an order-sharp small-radius obstruction of either curvature
sign. The chart may change arbitrarily with the radius. No uniform
derivative bounds on it are needed.

Work on closed subballs within the atlas domain and translate the
image of the center to zero. Use normal coordinates on the source,
so D(x,y) = d(exp x, exp y) is the actual distance, with no restriction
of connecting paths to the ball. For an open ball one can take the
closed test radius arbitrarily close to its radius. BallData uses the
radial distance property and a uniform relative comparison e of D² to
Euclidean squared distances. Its relative comparison alone gives the
upper estimate, applicable also in rough charts. In continuous metrics,
comparing quadratic forms to the center form on a larger coordinate
ball gives such bounds tending to zero. The source comments suggest
normal coordinates and give references for related comparisons.

For a smooth metric, e=G r² with G sufficiently large works in normal
coordinates by the second-order metric bound on a slightly larger ball.
Opposite radial distances are exact within the injectivity radius.
Take orthogonal x,y of length r in a fixed plane of sectional curvature K.
The classical normal-coordinate distance expansion gives

 D(±x,±y)² = 2r² − K r⁴/3 + O(r⁵).

See e.g. the distance Taylor expansion in the discussion of Riemannian
normal coordinates in MathOverflow 504126. Thus the absolute four-side
defect below divided by r⁴ tends to 4|K|/3. The second assertion
applies with k=|K| and rules out any coefficient below |K|/12 in front
of r², while normal coordinates give every coefficient above G.
The metric inputs are explicit. The comparison concerns arbitrary
continuous open charts, and the argument uses their image in the
same dimension to suppress the barycenter error of opposite points.
-/

namespace OMA.S_mo_466297

open Set Filter Metric
open scoped RealInnerProductSpace Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Relative (D : E → E → ℝ) (r e : ℝ) :=
  ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |D x y ^2 - ‖x-y‖^2| ≤ e * ‖x-y‖^2

def BallData (D : E → E → ℝ) (r e : ℝ) :=
  Relative D r e ∧ ∀ x, ‖x‖ ≤ r → D x 0 = ‖x‖ ∧ D x (-x) = 2*‖x‖

def Chart (f : E → E) (r : ℝ) :=
  f 0 = 0 ∧ ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r)

def Accuracy (D : E → E → ℝ) (r : ℝ) (f : E → E) (δ : ℝ) :=
  ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → |‖f x - f y‖^2 - D x y ^2| ≤ δ * D x y ^2

noncomputable def sides (D : E → E → ℝ) (x y : E) :=
  D x y ^2 + D x (-y) ^2 + D (-x) y ^2 + D (-x) (-y) ^2

def Signal (D : E → E → ℝ) (k : ℝ) :=
  ∀ a : ℝ, a < 4*k/3 → ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∃ x y, ‖x‖ = r ∧ ‖y‖ = r ∧ ⟪x,y⟫ = 0 ∧
      a*r^4 ≤ |sides D x y - 8*r^2|

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (D : E → E → ℝ),
    (∀ r e : ℝ, 0 < r → 0 ≤ e → e < 1 → Relative D r e →
      Accuracy D r id (e/(1-e))) ∧
    (∀ r e : ℝ, 0 < r → 0 ≤ e → e ≤ 1/4 → BallData D r e →
      ∀ x y, ‖x‖ = r → ‖y‖ = r → ⟪x,y⟫ = 0 →
        ∀ (f : E → E) (δ : ℝ), Chart f r → 0 ≤ δ → Accuracy D r f δ →
          |sides D x y - 8*r^2| ≤ 16*r^2*(δ+901*e^2)) ∧
    (∀ G k : ℝ, 0 ≤ G → (∀ᶠ r in 𝓝[>] (0:ℝ), BallData D r (G*r^2)) → Signal D k →
      ∀ c C : ℝ, c < k/12 → G < C → ∀ᶠ r in 𝓝[>] (0:ℝ),
        Accuracy D r id (C*r^2) ∧
        ∀ (f : E → E) (δ : ℝ), Chart f r → 0 ≤ δ → Accuracy D r f δ → c*r^2 < δ) := by
  sorry

end OMA.S_mo_466297

import Mathlib

/-!
# Uniform metric convergence with collapse of conjugate radius and blow-up of curvature

Source: https://mathoverflow.net/questions/347414 by Jialong Deng
Credit: @asieke

The comments suggest conjugate points and oscillating metrics. Here
the positive result uses uniform distortion of distances and convergence
in total variation of the original, unnormalized volume measures. The
counterexamples even converge in C¹ with exactly fixed area form.

For the positive result choose Borel g-orthonormal frames, for instance
by using a finite local atlas in order. At x write gₙ(v,w) = ⟪v,Aₙ(x)w⟫
in the frame, using the ordinary Euclidean inner product. On a closed
manifold C⁰ convergence is exactly uniform convergence of these operators
to the identity. Volume density is √det Aₙ. Write each piecewise smooth
path from x to y on [0,1] as a pair of its position and its velocity
in this frame. These are measurable and the speed is integrable. The
formula below takes the infimum over the same paths for every metric.
We only use nonemptiness of the families and boundedness of the base
distance, so the comparison also works with other path constraints.

For every ε, the identity is eventually an onto ε-isometry with
pushforward measures within ε uniformly on all measurable sets. This
gives both GH and measured GH convergence in the compact case, since
the measure bound implies the Prokhorov bound on the fixed target.

For the negative result take a fixed torus with x and y modulo 2π
and metric dx²/F(x) + F(x)dy². In arclength ds=dx/√F the warping
function is √F, with first derivative F′/2 and second derivative
√F F″/2. Hence Gaussian curvature is −F″/2. At a critical point of
F the parallel is geodesic, parametrized at unit speed by y=t/√F.
In a parallel normal frame the scalar Jacobi equation is j″+Kj=0.

For every prescribed β > 0 the proof attains both curvature extrema
±β² with the same surface and gives a nontrivial normal Jacobi field
vanishing at distance π/β along the geodesic x=0. The closeness budget
for the metric coefficients and their first derivatives is independent
of β. Taking β to infinity shows that the conjugate and injectivity
radii can tend to zero while the extremal curvatures diverge. The
coordinate calculations and the two uniform limits are formalized here.
-/

namespace OMA.S_mo_347414

open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace ENNReal ContDiff

abbrev Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Family (X E : Type) := X → X → Set (ℝ → X × E)

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def lengthIn (A : X → Frame E) (q : ℝ → X × E) :=
  ∫ t in Icc (0:ℝ) 1, √⟪(q t).2,A (q t).1 (q t).2⟫

noncomputable def distanceIn (P : Family X E) (A : X → Frame E) (x y : X) :=
  sInf (lengthIn A '' P x y)

noncomputable def volumeIn (μ : Measure X) (A : X → Frame E) :=
  μ.withDensity (fun x => ENNReal.ofReal (√((A x).det)))

def Paths [MeasurableSpace E] (P : Family X E) :=
  (∀ x y, (P x y).Nonempty ∧
    ∀ q ∈ P x y, Measurable q ∧ IntegrableOn (fun t => ‖(q t).2‖) (Icc (0:ℝ) 1)) ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, distanceIn P (fun _ => 1) x y ≤ D

def UniformLimit (P : Family X E) (μ : Measure X)
    (A : ℕ → X → Frame E) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∀ x y : X, |distanceIn P (A n) x y - distanceIn P (fun _ => 1) x y| ≤ ε) ∧
    IsFiniteMeasure (volumeIn μ (A n)) ∧
    ∀ s : Set X, MeasurableSet s → |(volumeIn μ (A n)).real s - μ.real s| ≤ ε

noncomputable def gaussian (F : ℝ → ℝ) (x : ℝ) := -deriv (deriv F) x / 2

def Torus (F : ℝ → ℝ) (δ : ℝ) :=
  ContDiff ℝ ∞ F ∧ Function.Periodic F (2*π) ∧ ∀ x : ℝ, 0 < F x ∧ (F x)⁻¹ * F x = 1 ∧
  |F x - 1| ≤ δ ∧ |(F x)⁻¹ - 1| ≤ δ ∧ |deriv F x| ≤ δ ∧
  |deriv (fun t => (F t)⁻¹) x| ≤ δ

theorem main :
    (∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Family X E) (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → X → Frame E),
      Paths P → (∀ n, Measurable (A n)) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, ‖A n x - 1‖ ≤ η) →
      UniformLimit P μ A) ∧
    (∀ δ β : ℝ, 0 < δ → 0 < β →
      ∃ F j : ℝ → ℝ, Torus F δ ∧ deriv F 0 = 0 ∧
        (∀ x, |gaussian F x| ≤ β^2) ∧ gaussian F 0 = β^2 ∧
        (∃ x, gaussian F x = -β^2) ∧
        ContDiff ℝ ∞ j ∧ j 0 = 0 ∧ deriv j 0 = 1 ∧ j (π/β) = 0 ∧
        (∀ t ∈ Ioo (0:ℝ) (π/β), 0 < j t) ∧
        ∀ t, deriv (deriv j) t + gaussian F 0 * j t = 0) := by
  sorry

end OMA.S_mo_347414

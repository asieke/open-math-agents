import Mathlib

/-!
# Cauchy maxima, endpoint conditioning, and discrete monitoring

Source: https://mathoverflow.net/questions/451217 (user169291)
Credit: @asieke

There are two different maxima in the question. For the sum of iid
Cauchy variables one takes the maximum at the integer times, starting
at zero. The real-variable recursion below also works with a terminal
payoff. In particular the ratio in the second identity gives a version
of the conditional probability given the final sum. Given the entire
path, the event is of course known.

The cited paper by Boyarchenko and Levendorskiĭ
(https://arxiv.org/abs/2209.12349) studies continuous monitoring.
The last conclusions below give the absence of a zero atom and an
explicit error bound for computing that CDF with the same recursion.
The bound holds also for joint probabilities with any measurable
terminal event. For conditioning on such an event of positive
probability divide both the integral and the error by its probability.
At fixed positive barrier and horizon, taking n = k³, m = k² and
b = a/(k+1) gives error O(1/k). The scale here is the usual Cauchy
scale, i.e. the coefficient of the absolute frequency in the exponent.

For the transform notation in the post, Lemma 4.3(2), equation (4.7)
of the cited paper includes α = 1 with equal jump coefficients and
gives a_q⁺ = 0. Randomizing the horizon with an independent rate-q
exponential gives q times the Laplace transform in time. The parameter
q is the killing rate. The angle ω₋ rotates a ray of the Fourier contour.
For x < a a negative angle gives damping exp((a−x) exp(y) sin(ω₋)).
One should keep inside the analyticity sector, leaving room on either
side for quadrature. The authors use −π/8 in their real-q example.
The recursion uses neither a random horizon nor a contour.
-/

namespace OMA.S_mo_451217

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable def law (r : ℝ) := cauchyMeasure 0 r.toNNReal

/-- Apply one-dimensional Cauchy convolutions with killing outside S. -/
noncomputable def run (r : ℝ) (S : Set ℝ) : ℕ → (ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, f => S.indicator f 0
  | n+1, f => run r S n (fun x => ∫⁻ z, S.indicator f (x+z) ∂law r)

noncomputable def cdf (r a : ℝ) (n : ℕ) := run r (Iic a) n (fun _ => 1)

noncomputable def bridge (r a : ℝ) (n : ℕ) (y : ℝ) : ℝ≥0∞ :=
  (Iic a).indicator (fun t => run r (Iic a) n (fun x => cauchyPDF 0 r.toNNReal (t-x)) /
    run r univ n (fun x => cauchyPDF 0 r.toNNReal (t-x))) y

def stays {Ω : Type*} (X : ℕ → Ω → ℝ) (S : Set ℝ) (n : ℕ) :=
  {ω | ∀ k ≤ n, X k ω ∈ S}

/-- The random walk in terms of its partial sums and independent steps. -/
def Walk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℝ) : Prop :=
  (∀ ω, X 0 ω = 0) ∧ (∀ n, Measurable (X n)) ∧
    ∀ n, HasLaw (fun ω => X (n+1) ω - X n ω) (law r) P ∧
      IndepFun (fun ω (k : Iic n) => X k ω) (fun ω => X (n+1) ω - X n ω) P

def below {Ω : Type*} (X : ℝ → Ω → ℝ) (T a : ℝ) :=
  {ω | ∀ t ∈ Icc 0 T, X t ω ≤ a}

/-- A right-continuous symmetric Cauchy process on nonnegative times. -/
def Process {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (γ : ℝ) : Prop :=
  (∀ ω, X 0 ω = 0) ∧ (∀ t, Measurable (X t)) ∧
  (∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧
  (∀ s t : ℝ, 0 ≤ s → s < t →
    HasLaw (fun ω => X t ω - X s ω) (law (γ*(t-s))) P) ∧
  ∀ s : ℝ, 0 ≤ s →
    IndepFun (fun ω (t : Icc 0 s) => X t ω)
      (fun ω (t : Ici s) => X t ω - X s ω) P

theorem main :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (r : ℝ), 0 < r → Walk P X r → ∀ (a : ℝ) (n : ℕ),
      P (stays X (Iic a) n) = cdf r a n ∧
      Measurable (bridge r a n) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        P (stays X (Iic a) (n+1) ∩ X (n+1) ⁻¹' A) =
          ∫⁻ y in A, bridge r a n y ∂P.map (X (n+1)))) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ → Ω → ℝ) (γ : ℝ), 0 < γ → Process P X γ →
      (∀ T > 0, P (below X T 0) = 0) ∧
      (∀ T : Ω → ℝ, (∀ᵐ ω ∂P, 0 < T ω) → P {ω | ω ∈ below X (T ω) 0} = 0) ∧
      ∀ (h a b : ℝ) (n m : ℕ), 0 < h → 0 < b → b < a → 0 < m → m ≤ n →
        0 ≤ (cdf (γ*h) a n).toReal - P.real (below X (n*h) a) ∧
        (cdf (γ*h) a n).toReal - P.real (below X (n*h) a) ≤
          10*Real.pi*(γ*(m*h))/(a-b) + b/(γ*(m*h)) + 2*(γ*h)/b ∧
        ∀ k : ℕ, n = k+1 → ∀ A : Set ℝ, MeasurableSet A →
          let d := (∫⁻ y in A, bridge (γ*h) a k y ∂P.map (X (n*h))).toReal -
            P.real (below X (n*h) a ∩ X (n*h) ⁻¹' A)
          0 ≤ d ∧ d ≤ (cdf (γ*h) a n).toReal - P.real (below X (n*h) a)) := by
  sorry

end OMA.S_mo_451217

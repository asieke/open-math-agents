import Mathlib

/-!
# Invariant laws and endpoint weights on the absorbing interval

Source: https://mathoverflow.net/questions/48971
Credit: @asieke. The question by user11484 and its comments ask in
particular how to determine the probabilities at the two endpoints.
Yuri Bakhtin pointed out the nonuniqueness and suggested the adjoint
equation. The questioner cited H. Tuckwell, On the First-Exit Time
Problem for Temporally Homogeneous Markov Processes (1976). We use
Krylov–Bogoliubov averaging and two Dynkin moment identities.

Assume the usual time-homogeneous Feller setting on the unit interval.
No drift, volatility or jump mechanism is specified in the question.
The first test uses only the transition operators. For each continuous
payoff, average along a finite time interval and maximize over the
starting point. The limit is the largest stationary expectation, and
the finite-time upper bounds for all payoffs characterize all stationary
probabilities. The single payoff x(1-x) detects whether any stationary
law puts mass in the interior. Endpoint laws are specified by their
integrals against continuous tests, allowing singular measures.

To select a law from a given start, take b to be the total infinitesimal
mean increment and a the infinitesimal second moment of increments.
For ordinary finite-rate jumps add the rate times E[Δ] to the drift
and the rate times E[Δ²] to the squared diffusion coefficient.
For the two tests x and x(1-x) the Dynkin identities below are exact,
including jumps across the interior. Suppose the loss R of x(1-x) is
strictly positive in the interior and dominates the absolute drift
up to a factor K. The finite-time first moment then approximates the
selected weight at 1, with error at most K times the remaining expected
x(1-x). An explicit bound using any affine lower estimate for R allows
arbitrarily slow vanishing of R at the endpoints. We also control every
Lipschitz payoff, and give weak convergence for every continuous payoff.
No finite hitting time is assumed.
-/

open MeasureTheory Filter Topology
open scoped unitInterval
noncomputable section
namespace OMA.S_mo_48971

abbrev Test := C(I, ℝ)
abbrev Law := ProbabilityMeasure I

/-- A Markov semigroup on continuous tests. Extend it constantly to negative
times if desired. Only nonnegative times enter any formula. -/
structure Flow where
  op : ℝ → Test →ₗ[ℝ] Test
  time : ∀ f, Continuous (fun t => op t f)
  initial : ∀ f, op 0 f = f
  compose : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ f, op s (op t f) = op (s+t) f
  positive : ∀ t, 0 ≤ t → Monotone (op t)
  unital : ∀ t, 0 ≤ t → op t 1 = 1
  absorbing : ∀ t, 0 ≤ t → ∀ f, op t f 0 = f 0 ∧ op t f 1 = f 1

def mean (μ : Law) (f : Test) := ∫ x, f x ∂(μ : Measure I)

def stationary (P : Flow) (μ : Law) : Prop :=
  ∀ t, 0 ≤ t → ∀ f, mean μ (P.op t f) = mean μ f

def mix (p : ℝ) (f : Test) := (1-p)*f 0 + p*f 1

def atEnds (μ : Law) : Prop :=
  ∃ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ ∀ f, mean μ f = mix p f

def coord : Test := ⟨fun x => (x : ℝ), continuous_subtype_val⟩

def spread : Test := coord * (1 - coord)

def average (P : Flow) (f : Test) (T : ℝ) : Test :=
  T⁻¹ • ∫ t in (0:ℝ)..T, P.op t f

def upper (P : Flow) (f : Test) (T : ℝ) := sSup (Set.range (average P f T))

def loss (b a : Test) : Test := a - (1 - (2:ℝ) • coord) * b

def moments (P : Flow) (b a : Test) : Prop :=
  ∀ (x : I) (T : ℝ), 0 ≤ T →
    P.op T coord x = coord x + (∫ t in (0:ℝ)..T, P.op t b x) ∧
    P.op T spread x = spread x - (∫ t in (0:ℝ)..T, P.op t (loss b a) x)

theorem main :
    ∀ P : Flow,
      (∀ f : Test, ∃ μ : Law, stationary P μ ∧
        (∀ ν : Law, stationary P ν → mean ν f ≤ mean μ f) ∧
        Tendsto (upper P f) atTop (𝓝 (mean μ f))) ∧
      (∀ μ : Law, stationary P μ ↔
        ∀ f : Test, ∀ T : ℝ, 0 < T → mean μ f ≤ upper P f T) ∧
      (∀ μ : Law, atEnds μ → stationary P μ) ∧
      ((∀ μ : Law, stationary P μ → atEnds μ) ↔
        Tendsto (upper P spread) atTop (𝓝 0)) ∧
      ∀ (b a : Test) (K : ℝ), 0 ≤ K → moments P b a →
        (∀ x, |b x| ≤ K * loss b a x) →
        (∀ x, 0 ≤ loss b a x) →
        (∀ x, 0 < spread x → 0 < loss b a x) →
        (∀ μ : Law, stationary P μ → atEnds μ) ∧
        ∀ x : I, ∃ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧
          (∀ f : Test, Tendsto (fun T => P.op T f x) atTop (𝓝 (mix p f))) ∧
          ∀ T : ℝ, 0 ≤ T →
            |P.op T coord x - p| ≤ K * P.op T spread x ∧
            (∀ (ε C : ℝ), 0 ≤ C → (∀ z, spread z ≤ ε + C * loss b a z) →
              0 < T → P.op T spread x ≤ ε + C * spread x / T) ∧
            ∀ (f : Test) (L : ℝ), 0 ≤ L →
              (∀ z w, |f z - f w| ≤ L * |coord z - coord w|) →
              |P.op T f x - mix p f| ≤ (2+K)*L*P.op T spread x := by
  sorry

end OMA.S_mo_48971
end

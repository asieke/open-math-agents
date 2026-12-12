import Mathlib

/-!
# Smoothing a planar Brownian path and inverting a smooth curve

Source: https://mathoverflow.net/questions/89145
Credit: @asieke. Question by chris in physics. Classical background on planar
neighborhood recurrence in Bishop and Peres, Fractals in Probability and
Analysis, chapter 7. We also track a prescribed open set of future increments.

The question leaves the smoothing unspecified. We treat every continuous
translation-equivariant rule on a bounded time window simultaneously.
Such a rule has the form B(t) + Φ(s ↦ B(t+Ls) − B(t)). This includes
normalized smooth compactly supported averages, allowing a shift of the
time origin and enlarging the integer L as needed. Even the positive
integer samples are dense after every cutoff, so no disk is missed.

We identify the Euclidean plane with ℂ. Only standard integer-block facts
about a two-sided planar Brownian motion started at zero are needed below.
The normal law with covariance m times the identity is specified by its
density on bounded Borel sets. The next increment path is independent of
the past, with stationary law on continuous paths. These hypotheses also
allow more general continuous processes on the negative time axis.

For the second claim we use local Hausdorff dimension, measured by the
dimensions in arbitrarily small balls. Even for any unbounded C¹ curve
that does avoid a disk, the inverted trace with its limiting center adjoined
has dimension one in every neighborhood of every point of its closure.
We do not take the dimension of the closure itself.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

noncomputable section
namespace OMA.S_mo_89145

abbrev Block := C(Icc (0:ℝ) 1, ℂ)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def window (B : ℝ → Ω → ℂ) (hp : ∀ ω, Continuous (fun t => B t ω)) (n L : ℕ)
    (ω : Ω) : Block :=
  ⟨fun u => B ((n:ℝ) + L * u.val) ω - B n ω,
    ((hp ω).comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).sub
      continuous_const⟩

def heat (m : ℕ) (z : ℂ) : ℝ :=
  Real.exp (-(‖z‖^2) / (2 * m)) / (2 * Real.pi * m)

structure BrownianBlocks (μ : Measure Ω) (F : Filtration ℕ mΩ) (B : ℝ → Ω → ℂ)
    (hp : ∀ ω, Continuous (fun t => B t ω)) : Prop where
  start : ∀ ω, B 0 ω = 0
  adapted : ∀ n : ℕ, Measurable[F n] (B n)
  gaussian : ∀ k m : ℕ, 0 < m → ∀ D : Set ℂ, MeasurableSet D → Bornology.IsBounded D →
    μ.real {ω | B ((k:ℝ)+m) ω - B k ω ∈ D} = ∫ z in D, heat m z
  visible : ∀ n L, @Measurable Ω Block (F (n+L)) (borel Block) (window B hp n L)
  stationary : ∀ n L, ∀ V : Set Block, IsOpen V →
    μ (window B hp n L ⁻¹' V) = μ (window B hp 0 L ⁻¹' V)
  fresh : ∀ n L, Indep (F n) (MeasurableSpace.comap (window B hp n L) (borel Block)) μ

theorem main :
    (∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ m) (B : ℝ → Ω → ℂ) (hp : ∀ ω, Continuous (fun t => B t ω)),
      BrownianBlocks μ F B hp →
      ∀ᵐ ω ∂μ, ∀ L : ℕ, 0 < L → ∀ Φ : Block → ℂ, Continuous Φ → ∀ T : ℕ,
        Dense (range fun n : ℕ => B ((T+n:ℕ):ℝ) ω + Φ (window B hp (T+n) L ω))) ∧
    (∀ (γ : ℝ → ℂ), ContDiff ℝ 1 γ → ∀ (c : ℂ) (R : ℝ), 0 < R →
      (∀ t, R ≤ dist (γ t) c) → (∀ b : ℝ, ∃ t, b < dist (γ t) c) →
      let S := range (EuclideanGeometry.inversion c R ∘ γ)
      c ∈ closure S ∧ ∀ x ∈ closure S, ∀ r : ℝ, 0 < r →
        dimH (insert c S ∩ ball x r) = 1) := by
  sorry

end OMA.S_mo_89145
end

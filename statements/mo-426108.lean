import Mathlib

/-!
# Differentiation and regular distributions for general real topological vector spaces

Source: https://mathoverflow.net/questions/426108
Question by vvd_tvs (CC BY-SA). Credit: @asieke

For the first question we verify the normed-domain formula from Jochen
Wengenroth's comment against Mathlib's TVS Fréchet derivative and include
uniqueness and continuity. The target needs no local convexity.

For the second, a vector-valued distribution on the real line can always
be defined to be a continuous linear map on scalar test functions, as in
Schwartz. We ask how much local convexity can be dropped while retaining
the basic operation of turning continuous compactly supported functions
into regular distributions. Already for curves supported in [0,1] there
is an exact threshold for complete metrizable spaces.

We require only the following compatibility, even for a target with
trivial continuous dual. If multiplying f by a test function produces
a finite sum of continuous scalar functions times fixed vectors, its
image under the distribution must be the usual termwise integral.
The span below encodes both the function and its prescribed value.
We impose no continuity in f and no integration postulate for curves
that are not finite rank. The positive result also gives all the
expected scalar pairings. The negative direction does not need
completeness, and the positive one does not need metrizability.

Compare the classical Mazur–Orlicz obstruction for Riemann integration.
Here the obstruction applies even if one does not ask for convergence
of any vector-valued Riemann sums.
-/

namespace OMA.S_mo_426108

open Set MeasureTheory Filter Topology

abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤

variable (E : Type) [AddCommGroup E] [Module ℝ E]

noncomputable def elementary : Submodule ℝ ((ℝ → E) × E) :=
  Submodule.span ℝ {p | ∃ (u : ℝ → ℝ) (x : E), Continuous u ∧
    p = ((fun t => u t • x), (∫ t in Icc (0:ℝ) 1, u t) • x)}

variable [TopologicalSpace E]

def Compatible (f : ℝ → E) (T : Test →L[ℝ] E) : Prop :=
  ∀ (φ : Test) (x : E), ((fun t => φ t • f t), x) ∈ elementary E → T φ = x

def Curves : Prop :=
  ∀ f : ℝ → E, Continuous f → (∀ t ∉ Icc (0:ℝ) 1, f t = 0) →
    ∃ T : Test →L[ℝ] E, Compatible E f T

theorem main :
    (∀ (X E : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [T2Space E] (f : X → E) (x : X) (L : X →L[ℝ] E),
      (HasFDerivAt f L x ↔ Tendsto
        (fun y => ‖y-x‖⁻¹ • (f y - f x - L (y-x))) (𝓝 x) (𝓝 0)) ∧
      (HasFDerivAt f L x → ContinuousAt f x ∧ ∀ M, HasFDerivAt f M x → L = M)) ∧
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [T2Space E] [FirstCountableTopology E],
      Curves E → LocallyConvexSpace ℝ E) ∧
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
        [ContinuousSMul ℝ E] [T2Space E] [CompleteSpace E] [LocallyConvexSpace ℝ E],
      Curves E ∧ ∀ f : ℝ → E, Continuous f → ∃ T : Test →L[ℝ] E,
        Compatible E f T ∧ ∀ (φ : Test) (l : E →L[ℝ] ℝ),
          l (T φ) = ∫ t in Icc (0:ℝ) 1, φ t * l (f t)) := by
  sorry

end OMA.S_mo_426108

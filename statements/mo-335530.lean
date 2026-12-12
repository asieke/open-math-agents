import Mathlib

/-!
# A functional limit theorem for sequential maximum likelihood

Source: https://mathoverflow.net/questions/335530 (Uchiha)
Credit: @asieke

We give regularity conditions and prove an equivalence with the classical
partial-sum invariance principle, plus an almost sure uniform relative
error bound all the way down to time zero.

Here L k ω is the log likelihood of the first k observations and T k ω
is a measurable choice of maximizer. Eventual local maximization suffices.
Assume strong consistency and the local strong law for the observed
information, with Fisher information 1/σ². The latter follows for instance
from a strong law at θ and an integrable local envelope on the third
derivative in the i.i.d. model. No rates are needed.

For i.i.d. sampling the scores at θ are partial sums. If the individual
scores have mean zero and variance 1/σ², the right normalization in the
score process below gives the ordinary Donsker theorem with limit σ B.
The equivalence therefore gives exactly the convergence asked for,
including tightness. It also applies to other likelihoods with a score
functional limit theorem. Values at sample size zero may be arbitrary.

Weak convergence on D[0,1] is expressed by the bounded Lipschitz test
criterion for the J1 metric. The test inequality uses all increasing
homeomorphisms of [0,1], bounding both time and value errors. We allow
tests on the whole function set for convenience. This gives the same
criterion on càdlàg paths, since bounded Lipschitz tests extend by the
infimum formula and clipping. Both finite-sample processes are càdlàg
with finitely many jumps. Brownian paths are continuous almost surely.
-/

namespace OMA.S_mo_335530

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

abbrev Time := Icc (0:ℝ) 1
abbrev Path := Time → ℝ

def JTest (F : Path → ℝ) : Prop :=
  (∀ x, |F x| ≤ 1) ∧ ∀ (x y : Path) (e : Time ≃o Time) (r : ℝ),
    (∀ t : Time, |(e t).val - t.val| ≤ r) →
    (∀ t : Time, |x t - y (e t)| ≤ r) → |F x - F y| ≤ r

def WeakJ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : ℕ → Ω → Path) (Z : Ω' → Path) : Prop :=
  ∀ F, JTest F →
    (∀ n, AEStronglyMeasurable (fun ω => F (X n ω)) P) ∧
    AEStronglyMeasurable (fun ω => F (Z ω)) Q ∧
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P) atTop (𝓝 (∫ ω, F (Z ω) ∂Q))

noncomputable def size (n : ℕ) (t : Time) := ⌊(n:ℝ) * t.val⌋₊

noncomputable def mle {Ω : Type} (T : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) : Path :=
  fun t => t.val * Real.sqrt n * (T (size n t) ω - θ)

noncomputable def score {Ω : Type} (L : ℕ → Ω → ℝ → ℝ) (θ σ : ℝ) (n : ℕ) (ω : Ω) : Path :=
  fun t => σ^2 * deriv (L (size n t) ω) θ / Real.sqrt n

def Regular (l : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (θ σ : ℝ) : Prop :=
  Tendsto a atTop (𝓝 θ) ∧
  (∀ᶠ k in atTop, IsLocalMax (l k) (a k)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ k in atTop, ∀ z, |z-θ| < δ →
      ContDiffAt ℝ 2 (l k) z ∧
      |σ^2 * deriv (deriv (l k)) z + (k:ℝ)| ≤ ε * k

theorem main :
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (L : ℕ → Ω → ℝ → ℝ) (T : ℕ → Ω → ℝ) (θ σ : ℝ), 0 < σ →
      (∀ k, Measurable (T k)) → (∀ k, Measurable fun ω => deriv (L k ω) θ) →
      (∀ᵐ ω ∂P, Regular (fun k => L k ω) (fun k => T k ω) θ σ) →
      ∀ B : ℝ≥0 → Ω' → ℝ, IsBrownianReal B Q →
      let Z := fun ω (t : Time) => σ * B ⟨t.val,t.property.1⟩ ω
      (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : Time,
        |mle T θ n ω t - score L θ σ n ω t| ≤ ε * (1 + |score L θ σ n ω t|)) ∧
      (WeakJ P Q (score L θ σ) Z ↔ WeakJ P Q (mle T θ) Z) := by
  sorry

end OMA.S_mo_335530

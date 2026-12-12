import Mathlib

/-!
# When can the graphs of iterates be traced as a regular curve?

Source: https://mathoverflow.net/questions/47862
Credit: @asieke. The question by Anixx is about graphs in the same
plane, possibly switching at intersections. Alex B. suggested endpoint
joins. AppliedSide located the first inner corner and compared the
one-sided slopes of two proposed branches. Here we allow switching
among all positive iterates, even infinitely often.

We separate ordinary path connectedness from regular C¹ tracing.
The first always holds for continuous self-maps of compact intervals.
For a general test for joining whole graphs, normalize the interval
to [-1,1] and run across it by x = cos t, reversing the direction on
alternate arcs. At a common endpoint the horizontal velocity is zero,
so regular joining up to positive changes of speed requires opposite
nonzero vertical velocities before reversal. We give the exact criterion
at a shared fixed endpoint value and a family of examples. Requiring the
joins at both ends allows either end to start the traversal.

The last result addresses arbitrary tracing in the interior, with
no prescribed order, parametrization or local finiteness of switches.
Every regular C¹ trace in the open square lies on a single iterate for
the entire cosine family 1 < b < 2, and avoids a vertical line. In
particular even through the exhibited interior point of the third
graph there is no regular C¹ arc of the union. This applies to the
question's b = √2, and rules out a regular analytic tracing as well.
-/

open Set
open scoped Real
noncomputable section
namespace OMA.S_mo_47862

def graphs (f : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ ∃ n : ℕ, p.2 = f^[n+1] p.1}

def arc (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := f^[n+1] (Real.cos t)

def ends : Set ℝ := {0, π}

def joins (f : ℝ → ℝ) : Prop :=
  (∀ n, ContDiffOn ℝ 1 (arc f n) (Icc 0 π)) ∧
  ∀ n, ∀ e ∈ ends, arc f n e = arc f (n+1) e ∧
    derivWithin (arc f n) (Icc 0 π) e * derivWithin (arc f (n+1)) (Icc 0 π) e < 0

def exampleMap (a x : ℝ) := -a*x*Real.sqrt (1-x^2)

def cosineMap (b x : ℝ) := -2*Real.cos (b * Real.arccos ((x-1)/2)) + 1

def corner (b : ℝ) := 1 + 2*Real.cos (π/b)

def obstruction (b : ℝ) : Prop :=
  let q := corner b
  let f := cosineMap b
  q ∈ Ioo (-1:ℝ) 3 ∧ f^[3] q ∈ Ioo (-1:ℝ) 3 ∧
    ∀ (S : Set ℝ), IsOpen S → IsPreconnected S →
    ∀ (X Y : ℝ → ℝ), ContDiffOn ℝ 1 X S → ContDiffOn ℝ 1 Y S →
      (∀ t ∈ S, X t ∈ Ioo (-1:ℝ) 3 ∧ Y t ∈ Ioo (-1:ℝ) 3) →
      (∀ t ∈ S, deriv X t ≠ 0 ∨ deriv Y t ≠ 0) →
      (∀ t ∈ S, (X t, Y t) ∈ graphs f (-1) 3) →
      ∃ n : ℕ, ∀ t ∈ S, Y t = f^[n+1] (X t) ∧ X t ≠ q

theorem main :
    (∀ (a b : ℝ), a ≤ b → ∀ f : ℝ → ℝ,
      ContinuousOn f (Icc a b) → MapsTo f (Icc a b) (Icc a b) →
      IsPathConnected (graphs f a b)) ∧
    (∀ (f : ℝ → ℝ) (p : ℝ), MapsTo f (Icc (-1) 1) (Ioo (-1) 1) →
      ContDiffOn ℝ 1 f (Ioo (-1) 1) → f p = p →
      ContDiffOn ℝ 1 (arc f 0) (Icc 0 π) →
      (∀ e ∈ ends, arc f 0 e = p ∧ derivWithin (arc f 0) (Icc 0 π) e ≠ 0) →
      (joins f ↔ deriv f p < 0)) ∧
    (∀ a : ℝ, 0 < a → a < 1 → joins (exampleMap a)) ∧
    (∀ b : ℝ, 1 < b → b < 2 → obstruction b) ∧ obstruction (Real.sqrt 2) := by
  sorry

end OMA.S_mo_47862
end

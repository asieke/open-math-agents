import Mathlib

/-!
# Extracting a leading profile of a sequence of harmonic functions

Source: https://mathoverflow.net/questions/39888
Question by Rbega. Credit: @asieke

The source asks for a criterion, a way of extracting the model, and useful
extra conditions. Following its examples and its proposed normalization at
the origin, a model means a single nonzero harmonic shape times a scalar
sequence tending to zero, with little-o error on every compact subset.
Signed scales allow sign changes. We treat both full sequences and subsequences.

The test uses fixed points accumulating at a single point on the half-radius
circle and circular L¹ means on a fixed exhaustion. It does not require knowing
a candidate limiting function. One of the sample values supplies the scale.
Bounded means alone after such normalization give subsequential extraction.
The final assertion separates the increasing homogeneous degrees in examples
3 and 4, even with an additive term negligible on some fixed interior disk.
-/

namespace OMA.S_mo_39888

open Complex Filter InnerProductSpace Metric Set
open scoped Topology

def disk : Set ℂ := ball 0 1

noncomputable def sample (j : ℕ) : ℂ := circleMap 0 (1 / 2) (1 / ((j : ℝ) + 1))

noncomputable def radius (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 2)

/-- A nonzero leading profile at the indicated signed scale. -/
def Profile (u : ℕ → ℂ → ℝ) (a : ℕ → ℝ) (v : ℂ → ℝ) : Prop :=
  Tendsto a atTop (𝓝 0) ∧ (∀ᶠ n in atTop, a n ≠ 0) ∧
  HarmonicOnNhd v disk ∧ (∃ z ∈ disk, v z ≠ 0) ∧
  TendstoLocallyUniformlyOn (fun n z => u n z / a n) v atTop disk

def HasModel (u : ℕ → ℂ → ℝ) : Prop := ∃ a v, Profile u a v

def ScaleBound (u : ℕ → ℂ → ℝ) (j : ℕ) : Prop :=
  (∀ᶠ n in atTop, u n (sample j) ≠ 0) ∧
  ∀ m : ℕ, ∃ B : ℝ, ∀ n : ℕ,
    Real.circleAverage (fun z => |u n z / u n (sample j)|) 0 (radius m) ≤ B

def RatioLimits (u : ℕ → ℂ → ℝ) (j : ℕ) : Prop :=
  ∀ k : ℕ, ∃ b : ℝ, Tendsto (fun n => u n (sample k) / u n (sample j)) atTop (𝓝 b)

/-- After subtracting the values at zero the functions are homogeneous,
and the constant term is negligible compared with interior values. -/
def EscapingDegrees (u : ℕ → ℂ → ℝ) : Prop :=
  (∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
    ∀ n, ∀ z ∈ disk, ∀ t ∈ Ioo (0 : ℝ) 1,
      u n (t • z) - u n 0 = t ^ (d n) * (u n z - u n 0)) ∧
  ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ z ∈ closedBall (0 : ℂ) r, |u n 0| ≤ ε * |u n z|

theorem main : ∀ u : ℕ → ℂ → ℝ, (∀ n, HarmonicOnNhd (u n) disk) →
    TendstoLocallyUniformlyOn u (fun _ => 0) atTop disk →
    (HasModel u ↔ ∃ j, ScaleBound u j ∧ RatioLimits u j) ∧
    (∀ j, ScaleBound u j → RatioLimits u j →
      ∃ v, Profile u (fun n => u n (sample j)) v ∧ v (sample j) = 1) ∧
    (∀ j, ScaleBound u j → ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧
      Profile (u ∘ φ) (fun n => u (φ n) (sample j)) v ∧ v (sample j) = 1) ∧
    (EscapingDegrees u → ∀ φ : ℕ → ℕ, StrictMono φ → ¬ HasModel (u ∘ φ)) := by
  sorry

end OMA.S_mo_39888

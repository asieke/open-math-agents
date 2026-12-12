import Mathlib

/-!
# Which families admit an intrinsic-volume growth profile?

Source https://mathoverflow.net/questions/160383

We treat finite real rates, and use nearest-integer rounding with ties
rounded up. Intrinsic volumes have the Steiner normalization. We specify
them via the equivalent Wills integral formula at all positive dilations,
including the ordinary end coefficients explicitly.

This answers the existence question for families of compact convex bodies
with positive log-concave intrinsic volumes. Positivity and log-concavity
are classical for full-dimensional convex bodies (Alexandrov–Fenchel).
They are explicit hypotheses here. No product inclusions between bodies
in different dimensions are assumed.

The criterion uses only ordinary volume and the distance integrals of
dilates with rational log-scale. Each of these must have an exponential
growth rate. For an interior proportion the formula is independent of
the rounding scheme, even for index drift of order o(n).
-/

open Set Filter Topology MeasureTheory
namespace OMA.S_mo_160383
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Bodies := ∀ n : ℕ, Set (Space n)
abbrev ArrayV := ℕ → ℕ → ℝ

def wills (K : Bodies) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x : Space n, Real.exp (-Real.pi * (Metric.infDist x
    ((fun y : Space n => Real.exp t • y) '' K n)) ^ 2)

def intrinsic (K : Bodies) (V : ArrayV) : Prop :=
  ∀ n : ℕ, 0 < n →
    IsCompact (K n) ∧ Convex ℝ (K n) ∧ (interior (K n)).Nonempty ∧
    V n 0 = 1 ∧ V n n = (volume (K n)).toReal ∧
    ∀ t : ℝ, wills K n t =
      ∑ j ∈ Finset.range (n+1), V n j * Real.exp ((j : ℝ) * t)

def logConcave (V : ArrayV) : Prop :=
  ∀ n : ℕ, 0 < n → (∀ j ≤ n, 0 < V n j) ∧
    ∀ j, j + 2 ≤ n → V n j * V n (j+2) ≤ V n (j+1) ^ 2

def nearest (n : ℕ) (θ : ℝ) := ⌊(n : ℝ)*θ + 1/2⌋₊

def score (V : ArrayV) (n j : ℕ) := Real.log (V n j) / n

def hasProfile (V : ArrayV) : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∃ v : ℝ,
    Tendsto (fun n => score V n (nearest n θ)) atTop (𝓝 v)

def volumeRate (K : Bodies) (v : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (volume (K n)).toReal / n) atTop (𝓝 v)

def scaleRates (K : Bodies) (P : ℚ → ℝ) : Prop :=
  ∀ t : ℚ, Tendsto (fun n : ℕ => Real.log (wills K n (t : ℝ)) / n) atTop (𝓝 (P t))

def recover (P : ℚ → ℝ) (θ : ℝ) := sInf (range fun t : ℚ => P t - θ * t)

theorem main :
    ∀ (K : Bodies) (V : ArrayV), intrinsic K V → logConcave V →
      (hasProfile V ↔ (∃ a, volumeRate K a) ∧ (∃ P, scaleRates K P)) ∧
      ∀ a P, volumeRate K a → scaleRates K P →
        ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ → ℕ, (∀ n, j n ≤ n) →
          Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 θ) →
            Tendsto (fun n => score V n (j n)) atTop (𝓝 (recover P θ)) := by
  sorry

end
end OMA.S_mo_160383

import Mathlib

/-!
# When is greedy one-dimensional matching asymptotically optimal?

Source: https://mathoverflow.net/questions/478543
Question by yfful (CC BY-SA).
Credit: @asieke

We take the continuous interval case explicitly permitted by the
question. We only require atomless laws with full support on their
respective nondegenerate compact intervals. We use quantile coordinates.
R and B are increasing homeomorphisms on the line, of which only the
restrictions to [0,1] specify the laws. This parametrization covers the
stated class. The CDF on its support is continuous and strictly increasing
from 0 to 1, so its inverse extends to such a homeomorphism by affine
tails. The intervals may overlap or be disjoint. Equal laws correspond
to equal quantiles on [0,1].

We first prove the formula for OPT over all probability couplings in
quantile coordinates. Since R and B have continuous inverses, this is
equivalent to transport between the two original laws. The diagonal
coupling is the monotone matching mentioned in the source answer.

Use two uniform random streams, transformed by R and B. Use their first
n points for each n, taking the blue stream in arrival order. This is
the iid model of randomly ordered blue arrivals, since a fresh independent
uniform shuffle of an iid sample has the same law at every fixed n.
The almost sure claim uses this nested arrival-order coupling across n.
Only pairwise independence within each stream is needed here.

The result holds simultaneously for every greedy matching, hence for
all choices of ties. Comparing distances and comparing their positive
powers give the same choices. Equal laws give almost sure convergence
to OPT. Unequal laws give a strictly positive eventual lower bound on
the gap, without needing to assume that the greedy costs have a limit.
-/

namespace OMA.S_mo_478543
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

abbrev Quantile := ℝ ≃o ℝ
def uniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

def price (α : ℝ) (R B : Quantile) (u v : ℝ) : ℝ := |R u - B v| ^ α
def opt (α : ℝ) (R B : Quantile) := ∫ u, price α R B u u ∂uniform

def coupling (γ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = uniform ∧ γ.map Prod.snd = uniform

def transport (α : ℝ) (R B : Quantile) (γ : Measure (ℝ × ℝ)) :=
  ∫ p, price α R B p.1 p.2 ∂γ

def stream {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (U i) ∧ P.map (U i) = uniform) ∧
    ∀ i j, i ≠ j → IndepFun (U i) (U j) P

abbrev Plan := ℕ → ℕ → ℕ

/-- σ n i is the index of the red point assigned to the i-th blue
arrival in the size n experiment, with indices starting at 0. -/
def greedy (R B : Quantile) (u v : ℕ → ℝ) (σ : Plan) : Prop :=
  ∀ n, BijOn (σ n) (Iio n) (Iio n) ∧
    ∀ i j : ℕ, i ≤ j → j < n →
      |R (u (σ n i)) - B (v i)| ≤ |R (u (σ n j)) - B (v i)|

def rnd (α : ℝ) (R B : Quantile) (u v : ℕ → ℝ) (σ : Plan) (n : ℕ) :=
  (∑ i ∈ Finset.range n, price α R B (u (σ n i)) (v i)) / (n : ℝ)

theorem main :
    ∀ (α : ℝ), 1 < α → ∀ R B : Quantile,
      (∃ γ, coupling γ ∧ transport α R B γ = opt α R B) ∧
      (∀ γ, coupling γ → opt α R B ≤ transport α R B γ) ∧
      (∀ u v, ∃ σ, greedy R B u v σ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U V : ℕ → Ω → ℝ), stream P U → stream P V →
        (EqOn R B (Icc 0 1) → ∀ᵐ ω ∂P, ∀ σ,
          greedy R B (fun i => U i ω) (fun i => V i ω) σ →
          Tendsto (rnd α R B (fun i => U i ω) (fun i => V i ω) σ)
            atTop (𝓝 (opt α R B))) ∧
        (¬ EqOn R B (Icc 0 1) → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, ∀ σ,
          greedy R B (fun i => U i ω) (fun i => V i ω) σ →
          ∀ᶠ n in atTop, opt α R B + δ ≤ rnd α R B (fun i => U i ω) (fun i => V i ω) σ n) := by
  sorry

end
end OMA.S_mo_478543

import Mathlib

/-!
# A finite matrix characterization of Hörmander convolution multipliers

Source: https://mathoverflow.net/questions/60234
Credit: @asieke. Question by Shaoming Guo. The class of operators is from
Hörmander, Estimates for translation invariant operators in Lᵖ spaces (1960).

For every dimension and every 1 ≤ p < q ≤ ∞ the following three-index
family of finite matrices determines membership and the exact norm.
The grid at level n can be any finite disjoint Borel subdivision of the
closed ball of radius n into pieces of diameter at most 1/(n+1).
The same sequence of grids works for every distribution and exponent.

A column uses the indicator of the input cell smoothed with the standard
unit-mass bump at radius 1/(k+1). A row takes the mean on an output cell.
The weighted sequence norms are written as the Lᵖ norms of the functions
constant on those cells, with value zero outside. Null cells have weight
zero. The criterion allows discarding any finite number of initial levels
of all three indices.
-/

open Set Metric MeasureTheory
open scoped ENNReal ContDiff SchwartzMap Convolution
noncomputable section
namespace OMA.S_mo_60234

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def radius (n : ℕ) := 1 / ((n:ℝ) + 1)

structure Grid (d n : ℕ) where
  count : ℕ
  cell : Fin count → Set (E d)
  measurable : ∀ i, MeasurableSet (cell i)
  separate : Pairwise (Function.onFun Disjoint cell)
  cover : (⋃ i, cell i) = closedBall 0 n
  small : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ radius n

variable {d n m : ℕ}

/-- Convolution on the Schwartz domain. -/
def act (v : 𝓢'(E d, ℂ)) (f : 𝓢(E d, ℂ)) (x : E d) : ℂ :=
  v (SchwartzMap.compSubConstCLM ℂ x
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f))

def step (P : Grid d n) (a : Fin P.count → ℂ) (x : E d) :=
  ∑ i, (P.cell i).indicator (fun _ => a i) x

def bump (d k : ℕ) : ContDiffBump (0 : E d) :=
  ⟨radius k / 2, radius k, by unfold radius; positivity,
    half_lt_self (by unfold radius; positivity)⟩

def column (P : Grid d n) (k : ℕ) (i : Fin P.count) : 𝓢(E d, ℂ) := by
  let u := (P.cell i).indicator (fun _ => (1:ℂ))
  have sub : P.cell i ⊆ closedBall 0 n := P.cover ▸ subset_iUnion P.cell i
  have hc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 n) (subset_trans (by
      intro x hx
      by_contra h
      exact hx (indicator_of_notMem h _)) sub)
  have hi : Integrable u volume := (integrable_indicator_iff (P.measurable i)).2
    (integrableOn_const (measure_ne_top_of_subset sub (measure_closedBall_lt_top.ne)))
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
  exact (hc.convolution (μ := volume) L
    ((bump d k).hasCompactSupport_normed (μ := volume))).toSchwartzMap
      (((bump d k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_right L hi.locallyIntegrable
        (bump d k).contDiff_normed)

def entry (v : 𝓢'(E d, ℂ)) (k : ℕ) (P : Grid d n) (Q : Grid d m)
    (j : Fin Q.count) (i : Fin P.count) :=
  ⨍ x in Q.cell j, act v (column P k i) x

def matrixBound (v : 𝓢'(E d, ℂ)) (p q C : ℝ≥0∞) (k : ℕ) (P : Grid d n) (Q : Grid d m) :=
  ∀ a : Fin P.count → ℂ,
    eLpNorm (step Q (fun j => ∑ i, entry v k P Q j i * a i)) q volume ≤
      C * eLpNorm (step P a) p volume

theorem main : ∀ d : ℕ, Nonempty (∀ n, Grid d n) ∧
    ∀ (G : ∀ n, Grid d n) (v : 𝓢'(E d, ℂ)) (p q C : ℝ≥0∞),
    1 ≤ p → p < q → C < ⊤ → ∀ N : ℕ,
      (∀ f : 𝓢(E d, ℂ), eLpNorm (act v f) q volume ≤ C * eLpNorm f p volume) ↔
      ∀ k ≥ N, ∀ n ≥ N, ∀ m ≥ N, matrixBound v p q C k (G n) (G m) := by
  sorry

end OMA.S_mo_60234
end

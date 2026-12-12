import Mathlib

/-!
# Can an affine transformation remove the lag from a Brownian integral?

Source and clarification in the comments, https://mathoverflow.net/questions/308112
MathOverflow question by Dormire, CC BY-SA. Formalization by @asieke.

The variable at lag r is the Itô integral on [r,1] of W(t)−W(t−r) against
dW(t). The requested transform, as specified by the asker, is subtraction
of a deterministic function of r followed by division by another nonzero
deterministic function of r. Both signs of the scale are allowed.

We use convergence in probability of left sums on dyadic subdivisions of
[r,1] to specify the integral. The integrand is continuous and adapted.
Existence is included. We state a negative answer together with a stronger
pairwise obstruction on [1/2,1) and the distinguishing moment formulas.
The optional request for a closed-form CDF is separate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace OMA.S_mo_308112

variable {Ω : Type*} [MeasurableSpace Ω]

def lag (a : ℝ≥0) : Prop := 0 < a ∧ a < 1

noncomputable def mesh (a : ℝ≥0) (n : ℕ) := (1-a) / 2^n

noncomputable def left (B : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (n : ℕ) (ω : Ω) :=
  let h := mesh a n
  ∑ i ∈ Finset.range (2^n), (B (a+i*h) ω - B (i*h) ω) *
    (B (a+(i+1)*h) ω - B (a+i*h) ω)

def Ito (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (I : Ω → ℝ) :=
  AEMeasurable I P ∧ TendstoInMeasure P (left B a) atTop I

def same (P : Measure Ω) (X Y : Ω → ℝ) (u v r s : ℝ) : Prop :=
  IdentDistrib (fun ω => (X ω - u) / v) (fun ω => (Y ω - r) / s) P P

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (_ : IsBrownianReal B P),
    (∀ a, lag a → ∃ I, Ito P B a I) ∧
    (∀ a I, lag a → 1 ≤ a+a → Ito P B a I →
      (∫ ω, I ω ∂P) = 0 ∧
      (∫ ω, I ω ^ 2 ∂P) = (a:ℝ)*(1-a) ∧
      (∫ ω, I ω ^ 3 ∂P) = (1-(a:ℝ))^2*(4*a-1)) ∧
    (∀ a b X Y, lag a → 1 ≤ a+a → lag b → 1 ≤ b+b →
      Ito P B a X → Ito P B b Y → ∀ u v r s, v ≠ 0 → s ≠ 0 →
      same P X Y u v r s → a = b) ∧
    ¬ ∃ (I : ℝ≥0 → Ω → ℝ) (f g : ℝ≥0 → ℝ),
        (∀ a, lag a → Ito P B a (I a) ∧ g a ≠ 0) ∧
        ∀ a b, lag a → lag b → same P (I a) (I b) (f a) (g a) (f b) (g b) := by
  sorry

end OMA.S_mo_308112

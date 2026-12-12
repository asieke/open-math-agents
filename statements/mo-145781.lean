import Mathlib

/-!
# An explicit universal summation matrix for quasianalytic Taylor series

Source: https://mathoverflow.net/questions/145781
Question by O.R. (CC BY-SA).
Credit: @asieke

The post recalls the existence of a summation matrix in one dimension
and notes the difficulty of computing it. As fedja suggested in the
comments, one can restrict to lines. Here we construct the matrix itself
by finite arithmetic and comparisons on M 0 through M n for row n.
We also give uniform quantitative error bounds, positivity in the weak
sense and exact reproduction of a growing initial interval of degrees.
The translation estimate adapts the author's argument for characteristic
functions in mo-206740.

We use the convention where M includes any factorial, so on a small
closed ball the class bounds are C R^j M j and the quasianalyticity
condition for a positive log-convex sequence is divergence of the sum
of M j / M (j+1). The formula applies in arbitrary real normed spaces.
In particular on finite-dimensional space, evaluation of the j-th
derivative on j copies of x is the usual homogeneous Taylor term
multiplied by j!. The matrix need not know the ball or the constants.
-/

namespace OMA.S_mo_145781
noncomputable section
open Filter
open scoped ContDiff

def radius (M : ℕ → ℝ) (k : ℕ) := M k / (4 * M (k+1))

def reach (M : ℕ → ℝ) (k l : ℕ) :=
  ∑ i ∈ Finset.range l, radius M (k+i)

/-- Largest precision guaranteed by the available number of orders. -/
def prec (M : ℕ → ℝ) (n : ℕ) :=
  ((Finset.range (n+1)).filter fun k : ℕ => (k : ℝ) ≤ reach M k (n-k)).sup id

def spanLen (M : ℕ → ℝ) (n : ℕ) := reach M (prec M n) (n - prec M n)

def shiftJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (h : ℝ) (a : ℕ → F) (j : ℕ) : F :=
  ∑ i ∈ Finset.range (n-j), (h ^ i / (i.factorial : ℝ)) • a (j+i)

/-- Translate jets starting from the highest orders and drop one order each time. -/
def walk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ℕ → ℝ) (k : ℕ) (a : ℕ → F) : ℕ → ℕ → F
  | 0 => a
  | l+1 => shiftJet (k+1) (radius M k) (walk M (k+1) a l)

def basisJet (j p : ℕ) := if p = j then (1 : ℝ) else 0

def weight (M : ℕ → ℝ) (n j : ℕ) :=
  if j ≤ n then
    walk M (prec M n) (basisJet j) (n - prec M n) 0 / spanLen M n ^ j
  else 0

def readout {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (M : ℕ → ℝ) (n : ℕ) (x : E) :=
  ∑ j ∈ Finset.range (n+1), weight M n j • iteratedFDeriv ℝ j f 0 (fun _ => x)

theorem main :
    ∀ (M : ℕ → ℝ), (∀ j, 0 < M j) →
    (∀ j, M (j+1) * M (j+1) ≤ M j * M (j+2)) →
    (¬ Summable fun j => M j / M (j+1)) →
      Tendsto (prec M) atTop atTop ∧
      (∀ n j, 0 ≤ weight M n j ∧ weight M n j ≤ 1 / (j.factorial : ℝ) ∧
        (j ≤ prec M n → weight M n j = 1 / (j.factorial : ℝ))) ∧
      ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (D C R : ℝ),
      0 < D → 0 < C → 0 < R →
      (∀ x, ‖x‖ ≤ D → ContDiffAt ℝ ∞ f x) →
      (∀ j x, ‖x‖ ≤ D → ‖iteratedFDeriv ℝ j f x‖ ≤ C * R^j * M j) →
      (∀ n, R*D ≤ (prec M n : ℝ) → ∀ x, ‖x‖ ≤ D →
        ‖readout f M n x - f x‖ ≤ C * M 0 / 2^(prec M n)) ∧
      TendstoUniformlyOn (readout f M) f atTop (Metric.closedBall 0 D) := by
  sorry

end
end OMA.S_mo_145781

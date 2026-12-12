import Mathlib

/-!
# Exact sample complexity of total variation estimation

Source: https://mathoverflow.net/questions/165477
Question by Anonymous (CC BY-SA).
Credit: @asieke

We give a nonasymptotic answer for each known distribution p, tolerance ε
and required success probability c (e.g. 2/3). There are m independent
draws from q. Arbitrary private randomization is allowed. The estimate
takes values in [0,1], as clipping to this range cannot increase error.
Success means absolute error at most ε, uniformly over all q.

The first m passing the test below is exactly the number of samples
needed. The test uses only countably many explicit inequalities. The
prior is any finite list of rational distributions and nonnegative
rational weights. There is no optimization over estimators. For each
observed word, slide a closed window of length 2ε
along the ordered list of TV distances and take the largest total
likelihood times weight inside. Sum these maxima over words and require
at least a fraction c of the total prior weight. The weights need not
sum to one. There is a universal quantifier over finite lists and weights,
so this is a variational formula, not a claim of an efficient algorithm.

The source answer suggests an asymptotic order. See also Jiao, Han and
Weissman, arXiv:1705.00807, on minimax rates under squared loss. Here
we use a fixed confidence threshold and give an exact criterion at
each sample size, together with an elementary finite upper bound.
-/

namespace OMA.S_mo_165477
noncomputable section
open MeasureTheory

def Dist (n : ℕ) := {q : Fin n → ℝ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

abbrev Word (n m : ℕ) := Fin m → Fin n
abbrev Answer := Set.Icc (0 : ℝ) 1
abbrev Estimator (n m : ℕ) := Word n m → ProbabilityMeasure Answer

variable {n m : ℕ}

def tv (p q : Dist n) : ℝ := (∑ i, |p.val i - q.val i|) / 2

def likelihood (q : Dist n) (s : Word n m) : ℝ := ∏ i, q.val (s i)

def hit (p q : Dist n) (ε : ℝ) : Set Answer := {z | |z.val - tv p q| ≤ ε}

def success (p q : Dist n) (ε : ℝ) (A : Estimator n m) : ℝ :=
  ∑ s, likelihood q s * (A s : Measure Answer).real (hit p q ε)

def feasible (p : Dist n) (ε c : ℝ) (m : ℕ) : Prop :=
  ∃ A : Estimator n m, ∀ q, c ≤ success p q ε A

def window {k : ℕ} (p : Dist n) (ε : ℝ) (Q : Fin k → Dist n) (w : Fin k → ℝ)
    (s : Word n m) (i : Fin k) : ℝ :=
  ∑ j, if tv p (Q i) ≤ tv p (Q j) ∧ tv p (Q j) ≤ tv p (Q i) + 2*ε
    then w j * likelihood (Q j) s else 0

def scan {k : ℕ} [NeZero k] (p : Dist n) (ε : ℝ) (m : ℕ)
    (Q : Fin k → Dist n) (w : Fin k → ℝ) : ℝ :=
  ∑ s : Word n m, Finset.univ.sup' Finset.univ_nonempty (window p ε Q w s)

def passes (p : Dist n) (ε c : ℝ) (m : ℕ) : Prop :=
  ∀ (k : ℕ) [NeZero k] (Q : Fin k → Dist n), (∀ i j, ∃ r : ℚ, (Q i).val j = r) →
    ∀ w : Fin k → ℚ, (∀ i, 0 ≤ w i) →
    c * (∑ j, (w j : ℝ)) ≤ scan p ε m Q (fun i => w i)

theorem main :
    ∀ {n : ℕ} (p : Dist n) (ε c : ℝ), 0 < ε → 0 < c → c < 1 →
      (∀ m, feasible p ε c m ↔ passes p ε c m) ∧
      (∀ m : ℕ, (n : ℝ) ≤ 4 * ε^2 * (1-c) * m → feasible p ε c m) ∧
      (∀ m, feasible p ε c m ↔ sInf {l | passes p ε c l} ≤ m) := by
  sorry

end
end OMA.S_mo_165477

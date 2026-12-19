import Mathlib

/-!
# Solving Mixed-Integer Non-Linear Optimization Problem

Source: https://mathoverflow.net/questions/321637
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The problem (indices `0, …, n-1` instead of `1, …, n`):

  minimize `∑ i, x i` over `x i ≥ 0`, `π i ∈ {0,1}`
  subject to `∑ i, π i * (q / (d + d * exp (a * b - a * s i * x i)) - c) ≥ t` and `∑ i, x i ≤ l`,

with `q d a b c t l > 0` and `s 0 > s 1 > … > s (n-1) > 0`. The question asks how to solve it, with and
without the binary variables `π`.

Answer formalized here: an exact solution method. The global minimum is attained at an explicit candidate
`(candX n a b s m e ν, candPi n k)` depending on two integers `k, m`, a flag `e` and one real parameter `ν`:
the selected items are the `k` items with the largest `s i`; among them the first `m` satisfy
`s i * x i ≥ b`, with `p i = (1 + √(1 - 4ν / s i)) / 2`, at most one further item (index `m`, when `e`) has
`p m = (1 - √(1 - 4ν / s m)) / 2`, all other `x i` are `0`; here `p i = 1 / (1 + exp (a * b - a * s i * x i))`,
so `s i * x i = invSig a b (p i)`. Moreover, unless the optimum is `x = 0`, the first constraint is tight, which
is one scalar equation for `ν`. So one solves the problem by enumerating the `O(n²)` patterns `(k, m, e)`,
solving one scalar equation in `ν` for each, and keeping the cheapest feasible candidate (if none is feasible,
the problem is infeasible). Without the binary variables the same holds with `k = n`.
-/

namespace OMA.S_mo_321637

/-- Feasibility for the problem with the binary variables `π`. -/
def Feasible (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ) (x π : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, π i = 0 ∨ π i = 1) ∧
    t ≤ ∑ i, π i * (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) ∧
    ∑ i, x i ≤ l

/-- Feasibility for the problem without the binary variables (they are removed from the constraint). -/
def FeasibleNB (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    t ≤ ∑ i, (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) ∧
    ∑ i, x i ≤ l

/-- The inverse of `y ↦ 1 / (1 + exp (a * b - a * y))` on `(0, 1)`. -/
noncomputable def invSig (a b p : ℝ) : ℝ := b + (Real.log p - Real.log (1 - p)) / a

/-- The candidate `x`: items `i < m` on the upper branch, item `m` (if `e`) on the lower branch, the rest `0`. -/
noncomputable def candX (n : ℕ) (a b : ℝ) (s : Fin n → ℝ) (m : ℕ) (e : Bool) (ν : ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < m then invSig a b ((1 + Real.sqrt (1 - 4 * ν / s i)) / 2) / s i
  else if (i : ℕ) = m ∧ e = true then invSig a b ((1 - Real.sqrt (1 - 4 * ν / s i)) / 2) / s i
  else 0

/-- The candidate `π`: select the `k` first items (those with the largest `s i`). -/
noncomputable def candPi (n k : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < k then 1 else 0

theorem main : ∀ (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ),
    0 < q → 0 < d → 0 < a → 0 < b → 0 < c → 0 < t → 0 < l →
    StrictAnti s → (∀ i, 0 < s i) →
    -- with the binary variables
    ((∃ x π, Feasible n q d a b c t l s x π) →
      ∃ (k m : ℕ) (e : Bool) (ν : ℝ), k ≤ n ∧ m ≤ k ∧ (e = true → m < k) ∧
        0 < ν ∧ (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
        Feasible n q d a b c t l s (candX n a b s m e ν) (candPi n k) ∧
        (∀ x π, Feasible n q d a b c t l s x π → ∑ i, candX n a b s m e ν i ≤ ∑ i, x i) ∧
        ((m = 0 ∧ e = false) ∨
          ∑ i, candPi n k i *
            (q / (d + d * Real.exp (a * b - a * s i * candX n a b s m e ν i)) - c) = t)) ∧
    -- without the binary variables
    ((∃ x, FeasibleNB n q d a b c t l s x) →
      ∃ (m : ℕ) (e : Bool) (ν : ℝ), m ≤ n ∧ (e = true → m < n) ∧
        0 < ν ∧ (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
        FeasibleNB n q d a b c t l s (candX n a b s m e ν) ∧
        (∀ x, FeasibleNB n q d a b c t l s x → ∑ i, candX n a b s m e ν i ≤ ∑ i, x i) ∧
        ((m = 0 ∧ e = false) ∨
          ∑ i, (q / (d + d * Real.exp (a * b - a * s i * candX n a b s m e ν i)) - c) = t)) := by
  sorry

end OMA.S_mo_321637

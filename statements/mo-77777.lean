import Mathlib

/-!
# Means and variances of iterated Kumaraswamy laws

Source: https://mathoverflow.net/questions/77777
Question by OctaviaQ (CC BY-SA).
Credit: @asieke

The author specifically asks in the comments to calculate and compare
means and variances at successive iterations. We take iterate zero to be
uniform, so iterate one is the usual Kumaraswamy law. The inverse map
gives the quantile of every iterate, including when both shape parameters
are nonintegral. The resulting formula for every positive integer moment
is a series of nonnegative terms. After m terms its error is at most
2^(-m), independently of both parameters, the iteration and the moment
order. All terms involve just finite sums and powers. We also bound the
error of the variance computed on the same grid.

All raw moments move in the same direction when a and b are on opposite
sides of one. For b = 1 there is a closed formula and an exact sign test
for the change of variance. In particular monotonicity of variance fails
on an open set of parameter pairs. The strict peak at the second iterate
persists under perturbing both parameters, including into the regime
where all raw moments decrease.
-/

namespace OMA.S_mo_77777
noncomputable section
open MeasureTheory Set Filter Topology

def F (a b x : ℝ) := 1 - (1 - x^a)^b

def Q (a b u : ℝ) := (1 - (1-u)^b⁻¹)^a⁻¹

def law (a b : ℝ) (n : ℕ) :=
  (volume.restrict (Icc (0:ℝ) 1)).map (Q a b)^[n]

def moment (a b : ℝ) (n p : ℕ) :=
  ∫ u in (0:ℝ)..1, ((Q a b)^[n] u)^p

def V (a b : ℝ) (n : ℕ) := moment a b n 2 - (moment a b n 1)^2

def grid (a b : ℝ) (n p N : ℕ) :=
  (∑ i ∈ Finset.range N, ((Q a b)^[n] ((i:ℝ)/N))^p) / N

def term (a b : ℝ) (n p m : ℕ) :=
  grid a b n p (2^(m+1)) - grid a b n p (2^m)

def Stats (a b : ℝ) (n : ℕ) : Prop :=
  IsProbabilityMeasure (law a b n) ∧
  (∀ x ∈ Icc (0:ℝ) 1, (law a b n).real (Iic x) = (F a b)^[n] x) ∧
  (∀ p, (∫ x, x^p ∂law a b n) = moment a b n p) ∧
  (∀ p, 0 < p → (∀ m, 0 ≤ term a b n p m) ∧
    HasSum (term a b n p) (moment a b n p)) ∧
  ∀ N : ℕ, 0 < N →
    (∀ p, grid a b n p N ≤ moment a b n p ∧
      moment a b n p ≤ grid a b n p N + 1/N) ∧
    |V a b n - (grid a b n 2 N - (grid a b n 1 N)^2)| ≤ 2/N

theorem main :
    (∀ a b : ℝ, 0 < a → 0 < b → (∀ n, Stats a b n) ∧
      (a ≤ 1 → 1 ≤ b → ∀ p, Antitone (fun n => moment a b n p)) ∧
      (1 ≤ a → b ≤ 1 → ∀ p, Monotone (fun n => moment a b n p))) ∧
    (∀ a : ℝ, 0 < a → ∀ n : ℕ,
      (∀ p : ℕ, moment a 1 n p = a^n / (a^n + p)) ∧
      V a 1 n = a^n / ((1+a^n)^2 * (2+a^n)) ∧
      (V a 1 n ≤ V a 1 (n+1) ↔
        0 ≤ (a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1))))) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
      V z.1 z.2 1 < V z.1 z.2 2 ∧ V z.1 z.2 3 < V z.1 z.2 2 := by
  sorry

end
end OMA.S_mo_77777

import Mathlib

/-!
# Negative linear bias for the half-logarithmic-integral prime bits

Source: https://mathoverflow.net/questions/82639 by user19727 (CC BY-SA).
Credit: @asieke, GPT-6.3 Astra. An earlier MathOverflow answer predicts
a bias heuristically. The argument here uses an unconditional theorem
about actual primes and does not assume a Poisson law or RH.

Number the bins starting at 1. The clock at an integer p is twice
the logarithmic integral from 2 to p. Thus the unique right-closed
bin containing a prime p > 2 has index ceil(clock p). Write X n for
the integer part of the right endpoint of bin n. The sum of the first
n signed bits is twice the number of distinct indices hit minus n.

We isolate two classical external number theory inputs. Neither
involves the number of occupied bins or the discrepancy.

* PNT is the prime number theorem with the elementary asymptotic
  li(t) ~ t/log t. Indeed clock(x+1) log x / x tends to 2, and
  twice the prime count excluding 2 divided by clock(x) tends to 1.
* Clusters follows from D. Mastrostefano, Positive proportion of short
  intervals containing a prescribed number of primes, Bull. Aust.
  Math. Soc. 100 (2019), 378–387, doi:10.1017/S0004972719000467.
  Take m = 3 and any sufficiently small fixed positive λ < 1/4.
  Apply the theorem at x/2 and discard starts below 3. Every interval
  [a,a+λ log a] counted there lies below x for large x, and dropping
  the requirement that there be exactly three primes only helps.

The theorem proves the transfer from those inputs, including a finite
bound on all the short starts in terms of the excess prime count.
The signed sum is eventually bounded above by a negative constant
times n. In particular even a bound little-o of n^(1/2+ε) fails for
each ε < 1/2. This settles the bit test without deciding RH.
-/

namespace OMA.S_mo_82639

open Filter Asymptotics Finset
noncomputable section
open scoped Classical

def clock (p : ℕ) : ℝ := ∫ t in (2 : ℝ)..(p : ℝ), 2 / Real.log t

def bin (p : ℕ) := ⌈clock p⌉₊

def primes (x : ℕ) := (Ioc 2 x).filter Nat.Prime

def occupied (x : ℕ) := (primes x).image bin

def hit (k : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧ (k : ℝ) < clock p ∧ clock p ≤ (k : ℝ) + 1

def total (n : ℕ) : ℝ :=
  ∑ k ∈ range n, if hit k then (1 : ℝ) else -1

def signedBits (X : ℕ → ℕ) (n : ℕ) : ℝ :=
  2 * ((occupied (X n)).card : ℝ) - n

def Endpoints (X : ℕ → ℕ) : Prop :=
  Tendsto X atTop atTop ∧ ∀ n : ℕ, 2 ≤ X n ∧ clock (X n) ≤ n ∧ (n : ℝ) < clock (X n + 1)

def PNT : Prop :=
  (∀ᶠ x : ℕ in atTop, clock (x + 1) * Real.log x ≤ 4 * x) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop,
    2 * ((primes x).card : ℝ) ≤ (1 + δ) * clock x

def starts (x : ℕ) := (Icc 3 x).filter fun a =>
  ∃ p ∈ primes x, ∃ q ∈ primes x, ∃ r ∈ primes x,
    a ≤ p ∧ p < q ∧ q < r ∧ 4 * ((r : ℝ) - a) ≤ Real.log a

def Clusters : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x ≤ ((starts x).card : ℝ)

theorem main :
    (∀ x : ℕ, (starts x).card ≤
      (⌈Real.log x⌉₊ + 1) * ((primes x).card - (occupied x).card)) ∧
    (∀ X : ℕ → ℕ, Endpoints X → ∀ n, total n = signedBits X n) ∧
    (Clusters → PNT → ∀ X : ℕ → ℕ, Endpoints X →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, total n ≤ -δ * n) ∧
      ∀ t : ℝ, t ≤ 1 → ¬ (total =o[atTop] fun n : ℕ => (n : ℝ) ^ t)) := by
  sorry

end
end OMA.S_mo_82639

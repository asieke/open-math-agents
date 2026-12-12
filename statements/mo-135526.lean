import Mathlib

/-!
# Quantitative semicircle law by finite oscillator wave packets

Source: https://mathoverflow.net/questions/135526
Credit: @asieke. The question cites Brézin, Itzykson, Parisi and Zuber
(1978) for the Fermi gas picture and T. Tao's notes on the Gaussian
unitary ensemble for the Hermite kernel.

Start at the one-particle density of the first n oscillator states, as
in the question. The functions are the probabilists' Hermite polynomials
times the square root of the standard normal density, divided by the
square root of k factorial. This is the oscillator -D² + x²/4. Its
spectral projection divided by n gives the mean empirical law of the
GUE, with position rescaled by the square root of n.

Make the classical projection precise with polar coordinates. On a
uniform unit disk the squared radius u is uniform on [0,1] and the angle
is uniform. For the first coordinate one may fold the angle into [0,π].
The pushforward by 2 √u cos θ is the semicircle of radius two.

A formal sharp phase-space cutoff would give the wrong finite-n density.
Instead truncate an oscillator coherent state at level n-1. Its squared
modulus is packet below, with t the unscaled squared radius. The angle
average of the quadratic displacement from the classical position has
a bulk term and an explicit contribution from the last level. These
identities and the radial estimate yield a bounded Lipschitz error at
most 4/√n. This is the mean law of the Hermite projector. No random
matrix concentration or individual-eigenfunction WKB limit is assumed.
-/

open MeasureTheory
open scoped Real
noncomputable section
namespace OMA.S_mo_135526

def normal (x : ℝ) := Real.exp (-(1/2)*x^2) / Real.sqrt (2*π)
def H (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
def angle (g : ℝ → ℝ) := (∫ θ in (0:ℝ)..π, g θ) / π
def classical (f : ℝ → ℝ) :=
  ∫ u in (0:ℝ)..1, angle (fun θ => f (2 * Real.sqrt u * Real.cos θ))
def quantum (n : ℕ) (f : ℝ → ℝ) :=
  (∑ k ∈ Finset.range n,
    (∫ x : ℝ, f (x / Real.sqrt n) * (H k x * H k x * normal x)) / (k.factorial:ℝ)) / (n:ℝ)

def poisson (k : ℕ) (t : ℝ) := Real.exp (-t) * t^k / (k.factorial:ℝ)
def mass (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range n, poisson k t
def amp (k : ℕ) (t : ℝ) := Real.exp (-t/2) * (Real.sqrt t)^k / (k.factorial:ℝ)
def packet (n : ℕ) (t θ x : ℝ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    (amp i t * amp j t * Real.cos (((i:ℝ)-j)*θ)) * (H i x * H j x * normal x)

theorem main : ∀ n : ℕ, 0 < n →
    (∀ t : ℝ, 0 ≤ t →
      (∀ θ : ℝ, (∀ x, 0 ≤ packet n t θ x) ∧ Integrable (packet n t θ) ∧
        (∫ x, packet n t θ x) = mass n t) ∧
      angle (fun θ => ∫ x : ℝ,
        (x - 2 * Real.sqrt t * Real.cos θ)^2 * packet n t θ x) =
        mass n t + 2*t*poisson (n-1) t) ∧
    (∫ t in Set.Ioi (0:ℝ), |mass n t - (Set.Ioc (0:ℝ) n).indicator (fun _ => (1:ℝ)) t|) ≤
        2 * Real.sqrt n ∧
    ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∀ x y, |f x - f y| ≤ |x-y|) →
      |quantum n f - classical f| ≤ 4 / Real.sqrt n := by
  sorry

end OMA.S_mo_135526
end

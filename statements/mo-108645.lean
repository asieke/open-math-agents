import Mathlib

/-!
# Finite matrix tests for an interpolated operator ball

Source: https://mathoverflow.net/questions/108645
Credit: @asieke. Background on the strip method in A. P. Calderón,
Intermediate spaces and interpolation, the complex method (1964).
For related periodic approximations see E. Avni, The periodic complex
method in interpolation spaces, arXiv:1203.4183.

A matrix is a list of Hilbert space columns, with ambient norm the
maximum column norm. This is exactly the ℓ¹ to ℓ² norm. The other
endpoint tests all combinations with coefficients in the unit polydisk.
We use the bounded continuous strip convention for complex interpolation.
The closed unit ball means the infimum of the boundary bounds is at most
one, with no requirement that an extremal family exist.

Here is a description involving only finite matrices. For each tolerance
δ choose any N with (1-δ²)^N ≤ δ³. Use a matrix polynomial of degree at
most N multiplied by (1-w²)/(1+δ-w²). The boundary inequalities are on
two closed semicircles. For fixed parameters the test is a finite
dimensional convex feasibility problem with semialgebraic constraints.
The test at bound one gives an inner approximation. Enlarging the bound
by 1 + 10 n δ / (1 - ‖p‖) gives an outer approximation, where p depends
only on the interpolation parameter. Intersecting these explicit outer
approximations gives the exact unit ball.
-/

open Complex Set
open scoped Real

noncomputable section
namespace OMA.S_mo_108645

abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Mat (n : ℕ) := Fin n → H n

variable {n : ℕ}

def act (A : Mat n) (x : Fin n → ℂ) : H n := ∑ j, x j • A j

def right (A : Mat n) (M : ℝ) : Prop :=
  ∀ x : Fin n → ℂ, ‖x‖ ≤ 1 → ‖act A x‖ ≤ M

def strip : Set ℂ := re ⁻¹' Icc 0 1
def inside : Set ℂ := re ⁻¹' Ioo 0 1

structure Family (F : ℂ → Mat n) (M : ℝ) : Prop where
  cont : ContinuousOn F strip
  diff : DifferentiableOn ℂ F inside
  bounded : ∃ C : ℝ, ∀ z ∈ strip, ‖F z‖ ≤ C
  leftBound : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M
  rightBound : ∀ z : ℂ, z.re = 1 → right (F z) M

def inBall (θ : ℝ) (A : Mat n) : Prop :=
  ∀ M : ℝ, 1 < M → ∃ F : ℂ → Mat n, Family F M ∧ F θ = A

def diskPoint (z : ℂ) : ℂ :=
  (exp (π * z * I) - I) / (exp (π * z * I) + I)

def damping (δ : ℝ) (w : ℂ) : ℂ := (1-w^2) / ((δ:ℂ) + (1-w^2))

def poly {N : ℕ} (Y : Mat n) (C : Fin N → Mat n) (w : ℂ) : Mat n :=
  Y + ∑ j, w^j.val • C j

def trial (δ : ℝ) {N : ℕ} (Y : Mat n) (C : Fin N → Mat n) (w : ℂ) : Mat n :=
  damping δ w • poly Y C w

def test (δ : ℝ) (N : ℕ) (θ : ℝ) (A : Mat n) (M : ℝ) : Prop :=
  ∃ Y : Mat n, ∃ C : Fin N → Mat n,
    trial δ Y C (diskPoint θ) = A ∧
    ∀ w : ℂ, ‖w‖ = 1 →
      (w.im ≤ 0 → ‖trial δ Y C w‖ ≤ M) ∧
      (0 ≤ w.im → right (trial δ Y C w) M)

def loss (n : ℕ) (θ δ : ℝ) : ℝ := 1 + 10 * n * δ / (1 - ‖diskPoint θ‖)

theorem main : ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, θ ∈ Ioo (0:ℝ) 1 →
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ N : ℕ, (1-δ^2)^N ≤ δ^3) ∧
    ∀ A : Mat n,
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ N : ℕ, test δ N θ A 1 → inBall θ A) ∧
    (inBall θ A ↔ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ N : ℕ,
      (1-δ^2)^N ≤ δ^3 → test δ N θ A (loss n θ δ)) := by
  sorry

end OMA.S_mo_108645
end

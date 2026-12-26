import Mathlib

/-!
# Harmonic energy of 48 points on the unit sphere in dimension 17

Source: https://arxiv.org/abs/math/0611451
Credit: @asieke

The 48-point, dimension-17 instance and the request for the exact minimum
are specified in the Left to Solve proposal. The dimension is the ambient
dimension, so the sphere is S¹⁶ and the exponent is 17 − 2 = 15.
No numerical candidate is assumed optimal.

The proposed exact value is an absolutely convergent series of rationals.
The finite terms use integer vectors, a corrected squared chord test and
a rational score. The two bounds certify a quadratic relative error in the
inverse resolution. This is an arithmetic expression for the infimum, with
a high enumeration cost. It does not identify a unique minimizing orbit.
-/

namespace OMA.S_harmonic_energy_on_higher_dimensional_spheres

abbrev Point := EuclideanSpace ℝ (Fin 17)

def pairs : Finset (Fin 48 × Fin 48) := Finset.univ.filter (fun p => p.1 < p.2)

def valid (X : Fin 48 → Point) : Prop := (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

noncomputable def energy (X : Fin 48 → Point) : ℝ :=
  ∑ p ∈ pairs, (1 / ‖X p.1 - X p.2‖) ^ 15

abbrev Row (m : ℕ) := Fin 17 → Fin (2 * m + 1)
abbrev Grid (m : ℕ) := Fin 48 → Row m

def coord {m : ℕ} (Y : Row m) (j : Fin 17) : ℤ := ((Y j).val : ℤ) - m

def sizeSq {m : ℕ} (Y : Row m) : ℤ := ∑ j, coord Y j ^ 2

def sepSq {m : ℕ} (Y Z : Row m) : ℤ := ∑ j, (coord Y j - coord Z j) ^ 2

def chord {m : ℕ} (Y Z : Row m) : ℕ :=
  Nat.findGreatest (fun j : ℕ =>
    (j : ℤ) ^ 2 * (sizeSq Y + sizeSq Z) + 200 * (m : ℤ) ^ 4 ≤
      2 * (m : ℤ) ^ 4 * sepSq Y Z) (3 * m ^ 2)

def cost {m : ℕ} (Y : Grid m) : ℚ :=
  if (∀ i, ((m : ℤ) - 5) ^ 2 ≤ sizeSq (Y i) ∧ sizeSq (Y i) ≤ ((m : ℤ) + 5) ^ 2) ∧
      (∀ p ∈ pairs, 0 < chord (Y p.1) (Y p.2)) then
    ∑ p ∈ pairs, ((m : ℚ) ^ 2 / chord (Y p.1) (Y p.2)) ^ 15
  else 4096

def approx (m : ℕ) : ℚ :=
  min 4096 (Finset.univ.inf' Finset.univ_nonempty (fun Y : Grid m => cost Y))

noncomputable def value : ℝ :=
  (approx 1024 : ℝ) +
    ∑' j : ℕ, ((approx (2 ^ (j + 11)) : ℝ) - (approx (2 ^ (j + 10)) : ℝ))

theorem main :
    IsGLB {e : ℝ | ∃ X : Fin 48 → Point, valid X ∧ energy X = e} value ∧
    Summable (fun j : ℕ =>
      |(approx (2 ^ (j + 11)) : ℝ) - (approx (2 ^ (j + 10)) : ℝ)|) ∧
    ∀ m : ℕ, 1024 ≤ m → value ≤ (approx m : ℝ) ∧
      (approx m : ℝ) ≤ (1 + 425000 / (m : ℝ) ^ 2) * value := by
  sorry

end OMA.S_harmonic_energy_on_higher_dimensional_spheres

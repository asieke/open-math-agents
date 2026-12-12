import Mathlib

/-!
# Uniform dyadic pointwise estimates for elliptic resolvent kernels

Source: https://mathoverflow.net/questions/120278
Credit: @asieke. Question by user23078. The MO answer points to
F. John, Plane Waves and Spherical Means (1955). The method here uses
smooth frequency localization and Fourier integration by parts.

Use Mathlib's Fourier normalization at -x, giving a positive phase
2πi⟨ξ,x⟩. For the phase in the question replace x by x/(2π).
The polynomial of order m is specified by a smooth homogenization Q.
For a polynomial use Q(s,y) = s^m P(y/s) extended by its top form at
zero. Only nonvanishing of the top form off zero is needed.

For each power p of the resolvent, including the requested p = 1,
the dyadic cutoff limit exists at every nonzero point and is independent
of the smooth cutoff. Constants are uniform for both signs of the
parameter outside any fixed interval (-L,L). Each summand is elementary.
For fixed parameter, splitting at 2^j comparable to 1/‖x‖ gives the
usual power, logarithmic or bounded behavior at the origin according to
the sign of d-mp. The far field has arbitrary inverse power decay.
The separate remainder estimate controls evaluation by finite integrals.
-/

open Filter Topology
open scoped FourierTransform ContDiff

noncomputable section
namespace OMA.S_mo_120278

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Elliptic {d : ℕ} (P : V d → ℝ) (m : ℕ) :=
  ∃ Q : ℝ × V d → ℝ, ContDiff ℝ ∞ Q ∧
    (∀ s : ℝ, 0 < s → ∀ y : V d, Q (s,y) = s^m * P (s⁻¹ • y)) ∧
    ∀ y : V d, y ≠ 0 → Q (0,y) ≠ 0

def Cut {d : ℕ} (χ : V d → ℝ) :=
  ContDiff ℝ ∞ χ ∧ (∀ y, ‖y‖ ≤ 1 → χ y = 1) ∧ ∀ y, 2 ≤ ‖y‖ → χ y = 0

def trunc {d : ℕ} (P χ : V d → ℝ) (p : ℕ) (l : ℝ) (x : V d) (j : ℕ) :=
  𝓕 (fun ξ => (χ (((2:ℝ)^j)⁻¹ • ξ) : ℂ) /
    ((l:ℂ) - Complex.I * P ξ)^p) (-x)

def major (d m p n : ℕ) (L l r : ℝ) (j : ℕ) :=
  let R := (2:ℝ)^j
  R^d / (R^m + (|l| - L))^p / (max 1 (R*r))^n

def rate (d m p n : ℕ) := (2:ℝ)^d / (2^(m*p) * 2^n)

theorem main :
    ∀ (d m p n : ℕ), 0 < m → 0 < p → d < n →
    ∀ P : V d → ℝ, Elliptic P m →
    ∀ L : ℝ, 0 < L →
    ∃ K : ℝ → V d → ℂ, ∀ χ : V d → ℝ, Cut χ →
      ∃ C : ℝ, 0 < C ∧
      ∀ l : ℝ, L ≤ |l| → ∀ x : V d, x ≠ 0 →
        Tendsto (trunc P χ p l x) atTop (𝓝 (K l x)) ∧
        Summable (major d m p n L l ‖x‖) ∧
        ‖K l x‖ ≤ C * ∑' j, major d m p n L l ‖x‖ j ∧
        ∀ j, ‖K l x - trunc P χ p l x j‖ ≤
          C * (rate d m p n)^(j+1) / ((1 - rate d m p n) * ‖x‖^n) := by
  sorry

end OMA.S_mo_120278
end

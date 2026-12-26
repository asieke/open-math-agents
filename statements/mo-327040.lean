import Mathlib

/-!
# Time-domain scattering by a disk in two dimensions

Source: https://mathoverflow.net/questions/327040/is-the-exact-solution-of-the-wave-equation-for-the-scattering-of-waves-by-a-disk
Credit: @asieke

The question asks for an explicit representation, allowing sums and integrals
as clarified by the author. It does not prescribe an incident field or a
boundary condition. We specify incident data by a causal pulse and impose
zero total field on the circle. This gives a family of transient radial
solutions for every radius and wave speed. The formula is for those data,
without a claim about all possible incident waves.

The kernel pairs a circular average with a retarded integral. For b positive
the upper cutoff can equivalently be infinity since cosh s ≥ s for s ≥ 0.
The temporal argument z is time measured in distance units. At the circle
the incident and scattered kernels agree with opposite signs.
-/

namespace OMA.S_mo_327040

/-- A twice continuously differentiable pulse vanishing up to time zero. -/
def Causal (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ z : ℝ, z ≤ 0 → f z = 0

noncomputable def kernel (f : ℝ → ℝ) (z a b : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(1 + (|z| + |a| + 1) / b),
    ∫ θ in (0 : ℝ)..Real.pi, f (z + a * Real.cos θ - b * Real.cosh s)

noncomputable def incident (f : ℝ → ℝ) (R c t x y : ℝ) : ℝ :=
  kernel f (c * t) (Real.sqrt (x ^ 2 + y ^ 2)) R

noncomputable def scattered (f : ℝ → ℝ) (R c t x y : ℝ) : ℝ :=
  -kernel f (c * t) R (Real.sqrt (x ^ 2 + y ^ 2))

def twiceAt (u : ℝ → ℝ) (s : ℝ) : Prop :=
  DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ (deriv u) s

/-- The pointwise Cartesian wave equation, including existence of derivatives. -/
def WaveAt (c : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : Prop :=
  twiceAt (fun τ => u τ x y) t ∧ twiceAt (fun ξ => u t ξ y) x ∧
  twiceAt (fun η => u t x η) y ∧
  deriv (deriv (fun τ => u τ x y)) t =
    c ^ 2 * (deriv (deriv (fun ξ => u t ξ y)) x + deriv (deriv (fun η => u t x η)) y)

theorem main :
    (∃ f : ℝ → ℝ, Causal f ∧ ∀ z : ℝ, 0 < z → z < 1 → 0 < f z) ∧
    ∀ (R c : ℝ), 0 < R → 0 < c → ∀ f : ℝ → ℝ, Causal f →
      ∀ t x y : ℝ, let r := Real.sqrt (x ^ 2 + y ^ 2)
        WaveAt c (incident f R c) t x y ∧
        (R < r → WaveAt c (scattered f R c) t x y) ∧
        (r = R → incident f R c t x y + scattered f R c t x y = 0) ∧
        (c * t + r ≤ R → incident f R c t x y = 0) ∧
        (R ≤ r → c * t + R ≤ r → scattered f R c t x y = 0) ∧
        ((∀ z : ℝ, 0 < z → z < 1 → 0 < f z) →
          (R < c * t + r → c * t + r < R + 1 → 0 < incident f R c t x y) ∧
          (R ≤ r → r < c * t + R → c * t + R < r + 1 → scattered f R c t x y < 0)) := by
  sorry

end OMA.S_mo_327040

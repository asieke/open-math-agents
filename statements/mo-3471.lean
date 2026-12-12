import Mathlib

/-!
# A simultaneous large-g Fourier estimate for the Van der Pol cycle

Source: https://mathoverflow.net/questions/3471
Credit: @asieke. Question by Ricardo. For classical relaxation asymptotics
see H. Bavinck and J. Grasman, The method of matched asymptotic expansions
for the periodic solution of the Van der Pol equation, TN 73/73 (1973).

Use slow time s = t/g, ρ³ = g⁻² and P = T(g)/(2g). Then V = X' and
ρ³ V' = (1-X²)V-X. Use the standard phase of the nonconstant cycle,
starting at its positive maximum and descending to the opposite extremum
in half a period, with the usual half-wave antisymmetry. These qualitative
cycle properties are specified explicitly. Neither an amplitude asymptotic
nor bounds on the fast passage are hypotheses.

For the descending half-cycle written on the unit interval, mode is the
normalized full-period complex Fourier coefficient, using antisymmetry
to fold the integral. Thus all even coefficients vanish exactly. The
limiting profile is specified uniquely inside the interval by inversion
of y ↦ (y²-1)/2 - log y on [1,2]. Endpoint values have no effect.

The period estimate quoted in the question gives P = H + O(ρ²).
The inequality below therefore gives an absolute O(g^(-4/3)) remainder
simultaneously for all harmonics, even when the index varies with g.
The theorem keeps the period error separate, so one can also use any
independent bound or measurement of P.
-/

open Set Real
noncomputable section
namespace OMA.S_mo_3471

def reduced (y : ℝ) := (y^2-1)/2 - log y
def H := reduced 2

structure Cycle (ρ P : ℝ) (X V : ℝ → ℝ) : Prop where
  position : ∀ s, HasDerivAt X (V s) s
  velocity : ∀ s, HasDerivAt V (((1 - X s^2)*V s - X s) / ρ^3) s
  anti : ∀ s, X (s+P) = -X s
  peak : 1 ≤ X 0
  start : V 0 = 0
  finish : V P = 0
  down : ∀ s ∈ Icc 0 P, V s ≤ 0

def mode (F : ℝ → ℝ) (n : ℕ) :=
  (1 - (-1:ℂ)^n) / 2 *
    ∫ r in (0:ℝ)..1, (F r : ℂ) * Complex.exp (↑(-π * (n:ℝ) * r) * Complex.I)

theorem main :
    ∃ Z : ℝ → ℝ, Antitone Z ∧
      (∀ r ∈ Ioo (0:ℝ) 1, Z r ∈ Icc (1:ℝ) 2 ∧ reduced (Z r) = H * (1-r)) ∧
      ∀ (ρ P : ℝ) (X V : ℝ → ℝ), 0 < ρ → ρ ≤ 1/20 → 0 < P → P ≤ 2 →
        Cycle ρ P X V →
        (∫ r in (0:ℝ)..1, |X (P*r) - Z r|) ≤ 3000*ρ^2 + 64*|P-H| ∧
        ∀ n, ‖mode (fun r => X (P*r)) n - mode Z n‖ ≤ 3000*ρ^2 + 64*|P-H| := by
  sorry

end OMA.S_mo_3471
end

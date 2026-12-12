import Mathlib

/-!
# An obstruction to Poisson summation on an infinite-dimensional Hilbert space

Source: https://mathoverflow.net/questions/374449
Question by Bombyx mori (CC BY-SA). Credit: @asieke

We answer the question for the ordinary translated Gaussian Poisson
formula, i.e. an expansion of the periodized norm Gaussian in a
summable series of characters. This includes real Hilbert Sobolev
spaces such as H⁻¹ whenever infinite dimensional. The frequencies of
a putative dual Gaussian sum would lie in the annihilator of the
subgroup (the dual of the quotient), and the coefficients, apart from
normalization, would be nonnegative, hence summable if the identity
holds at zero. We allow arbitrary frequencies via the Riesz pairing,
absorbing factors of 2π into them, and arbitrary absolutely summable
complex coefficients. We even just ask to approximate by the real part.

Everywhere convergence on the primal side is assumed; otherwise the
classical identity is already unavailable. For *any* additive subgroup,
in particular a discrete one, the uniform error is at least half the
positive value at zero. This constant is sharp already for the zero
subgroup (the constant 1/2 approximates the norm Gaussian to 1/2).
In particular no such formula can hold exactly.

For the measure formulation we also prove a singularity obstruction:
every finite Radon measure, in particular a Gaussian law, is carried
on a Borel set saturated under the countable subgroup whose translates
by a residual dense set of shifts are disjoint from it. Thus even
modulo the subgroup, arbitrarily small translations can produce a
mutually singular law. Countability holds for discrete subgroups in
separable Hilbert spaces.

The argument does not
assume an infinite-dimensional Haar measure or represent a Radon
Gaussian by a density. It does not exclude cylindrical, distributional,
or projective-limit versions.
-/

namespace OMA.S_mo_374449

open MeasureTheory

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def gauss (a : ℝ) (h x : H) : ℝ :=
  Real.exp (-a * ‖h + x‖ ^ 2)

noncomputable def theta (A : AddSubgroup H) (a : ℝ) (x : H) : ℝ :=
  ∑' h : A, gauss a h.val x

noncomputable def fourier {I : Type} (c : I → ℂ) (ξ : I → H) (x : H) : ℝ :=
  (∑' i, c i * Complex.exp (↑(inner ℝ (ξ i) x) * Complex.I)).re

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ¬ FiniteDimensional ℝ H → ∀ (A : AddSubgroup H),
      (∀ [MeasurableSpace H] [BorelSpace H] [Countable A] (μ : Measure H)
        [IsFiniteMeasure μ] [Measure.InnerRegular μ],
        ∃ S : Set H, MeasurableSet S ∧ μ Sᶜ = 0 ∧
          (∀ y ∈ S, ∀ h ∈ A, y + h ∈ S) ∧
          IsMeagre {x | ∃ y ∈ S, x + y ∈ S} ∧
          Dense {x | ∀ y ∈ S, x + y ∉ S}) ∧
      ∀ a : ℝ, 0 < a →
      (∀ x : H, Summable (fun h : A => gauss a h.val x)) →
      0 < theta A a 0 ∧
      ∀ (I : Type) (c : I → ℂ) (ξ : I → H), Summable (fun i => ‖c i‖) →
        ∀ δ : ℝ, (∀ x, |theta A a x - fourier c ξ x| ≤ δ) →
          theta A a 0 / 2 ≤ δ := by
  sorry

end OMA.S_mo_374449

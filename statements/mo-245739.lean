import Mathlib

/-!
# Wiener-Ikehara Theorem and Signal Processing

Source: https://mathoverflow.net/questions/245739
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

The asker quotes the trigonometric lemma of Montgomery–Vaughan used in the proof of the Wiener–Ikehara theorem:
for every `ε > 0` there are `T` and two functions `f₋, f₊ ∈ L¹(ℝ)` with
`f₋(x) ≤ e^{-x} 1_{ℝ^-} ≤ f₊(x)`, `f̂±(t) = 0` unless `|t| < T`, and `1 - ε < ∫ f₋ < ∫ f₊ < 1 + ε`,
and asks how such a construction is achieved.

## The formal statement

`main` is that lemma: for every `ε > 0` there exist `T` and real functions `f₋, f₊` with all the listed
properties. (A proof of `main` exhibits such functions.)

Conventions.
* Sign: read literally, `e^{-x} 1_{x < 0}` is `≥ 1` on the whole negative half-line, so it is not integrable and no
  integrable `f₊` can lie above it (and its mass is not `1`): this is a typo. The function of mass `1` that appears
  in Wiener–Ikehara is `e^{-x} 1_{x ≥ 0}`; the other way to fix the typo is its mirror image `e^{x} 1_{x ≤ 0}`.
  `main` states the lemma for BOTH.
* The point `0` (whether `ℝ^-` contains it): the lower bound is required against the open half-line
  (`expNegOpen`, value `0` at `0`) and the upper bound against the closed one (`expNegClosed`, value `1` at `0`).
  Since `expNegOpen ≤ expNegClosed`, this is the strongest form: it gives the inequalities for either convention.
* Fourier transform: Mathlib's `𝓕 f t = ∫ e^{-2πi x t} f x dx` of the complexified real function. Since `T` is
  arbitrary (existential), the normalisation of the frequency variable does not matter.
* `L¹(ℝ)` is `Integrable` for Lebesgue measure; the inequalities hold at every point `x`.
-/

namespace OMA.S_mo_245739

open MeasureTheory FourierTransform

/-- `e^{-x}` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def expNegOpen (x : ℝ) : ℝ := Set.indicator (Set.Ioi 0) (fun y => Real.exp (-y)) x

/-- `e^{-x}` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def expNegClosed (x : ℝ) : ℝ := Set.indicator (Set.Ici 0) (fun y => Real.exp (-y)) x

/-- Mirror image: `e^{x}` for `x < 0` and `0` for `x ≥ 0`. -/
noncomputable def expOpenNeg (x : ℝ) : ℝ := Set.indicator (Set.Iio 0) Real.exp x

/-- Mirror image: `e^{x}` for `x ≤ 0` and `0` for `x > 0`. -/
noncomputable def expClosedNeg (x : ℝ) : ℝ := Set.indicator (Set.Iic 0) Real.exp x

/-- The properties of the lemma: `f₋ = fm` and `f₊ = fp` are in `L¹(ℝ)`, their Fourier transforms vanish unless
`|t| < T`, `fm ≤ lo` and `up ≤ fp` everywhere, and `1 - ε < ∫ fm < ∫ fp < 1 + ε`. -/
def IsBandLimitedSandwich (lo up : ℝ → ℝ) (ε T : ℝ) (fm fp : ℝ → ℝ) : Prop :=
  Integrable fm ∧ Integrable fp ∧
  (∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (fm x : ℂ)) t = 0) ∧
  (∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (fp x : ℂ)) t = 0) ∧
  (∀ x : ℝ, fm x ≤ lo x) ∧ (∀ x : ℝ, up x ≤ fp x) ∧
  1 - ε < ∫ x, fm x ∧ (∫ x, fm x) < ∫ x, fp x ∧ (∫ x, fp x) < 1 + ε

/-- The Montgomery–Vaughan lemma: for every `ε > 0` there exist `T` and `f₋, f₊ ∈ L¹(ℝ)` with
`f₋ ≤ e^{-x} 1_{x ≥ 0} ≤ f₊`, `f̂±(t) = 0` unless `|t| < T`, and `1 - ε < ∫ f₋ < ∫ f₊ < 1 + ε`;
and likewise for the mirror image `e^{x} 1_{x ≤ 0}`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    (∃ T : ℝ, ∃ fm fp : ℝ → ℝ, IsBandLimitedSandwich expNegOpen expNegClosed ε T fm fp) ∧
    (∃ T : ℝ, ∃ fm fp : ℝ → ℝ, IsBandLimitedSandwich expOpenNeg expClosedNeg ε T fm fp) := by
  sorry

end OMA.S_mo_245739

import Mathlib

/-!
# Almost a Green formula

Source: https://mathoverflow.net/questions/156542
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question

Let `Ω = ℝ^{n-1} × {x_n > 0}`, `v ∈ L²(Ω)` and `φ ∈ C^∞(Ω̄)` with compact support in `Ω̄`.
What is the lowest regularity on `v` needed for
`(1/2) ∫_Ω |v|² ∂_{x_n} φ = - ∫_Ω (∂_{x_n} v, v) φ - (1/2) ∫_{ℝ^{n-1}} |v(x',0)|² φ(x',0) dx'`
to hold? In particular, does the equality hold if `v ∈ H^{1/2}((0,+∞), L²(ℝ^{n-1}))`?

## Formalisation

`main` is the precise (in particular) claim: for every `n ≥ 1`, every `v ∈ L²(Ω)` that lies in
`H^{1/2}((0,∞); L²(ℝ^{n-1}))` and every test function `φ`, the formula holds.

* Points of `ℝ^{n-1} × ℝ` are pairs `(x', x_n)`, with `ℝ^{n-1} = EuclideanSpace ℝ (Fin (n - 1))`
  (Lebesgue measure); `v` is scalar, as in `L²(ℝ^{n-1})`.
* `H^{1/2}((0,∞); L²(ℝ^{n-1}))` is the Sobolev–Slobodeckij space: `v ∈ L²(Ω)` and
  `∫_0^∞ ∫_0^∞ ‖v(·,s) - v(·,t)‖²_{L²(ℝ^{n-1})} / |s - t|² ds dt < ∞`.
* `φ ∈ C^∞(Ω̄)` with compact support in `Ω̄`: by Seeley's extension theorem these are exactly the
  restrictions to `Ω̄` of smooth compactly supported functions on `ℝ^{n-1} × ℝ`, which is what we use.
* The formula holds means that its terms exist and the equality is true:
  - `v(·,0)` is the boundary trace `g`: `g` is measurable and `v(·,t) → g` in `L²_loc(ℝ^{n-1})` as
    `t → 0+` (essential limit in `t`, so it does not depend on the representative of `v`);
  - for `v ∈ H^{1/2}` the derivative `∂_{x_n} v` is in general only a distribution, not a function,
    so the middle term `∫_Ω (∂_{x_n} v, v) φ` is the pairing of the distribution `∂_{x_n} v` with
    `v φ`, obtained (as for any distributional derivative) as the limit of forward difference
    quotients: `∫_Ω (∂_{x_n} v, v) φ = lim_{h → 0+} ∫_Ω (v(x', x_n + h) - v(x', x_n))/h · v φ`.
    The shift `x_n ↦ x_n + h` maps `Ω` into itself, so these integrals exist for `v ∈ L²(Ω)`; the
    limit is the usual integral when `∂_{x_n} v ∈ L²`, and the `H^{-1/2}`/`H^{1/2}` pairing when
    `φ` vanishes near `x_n = 0`;
  - `|g|² φ(·,0) ∈ L¹(ℝ^{n-1})` and the displayed equality holds.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_156542

/-- `ℝ^{n-1}`, the boundary hyperplane of the half-space. -/
abbrev Bdry (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n - 1))

/-- The open half-space `Ω = ℝ^{n-1} × {x_n > 0}`, points written `(x', x_n)`. -/
def halfSpace (n : ℕ) : Set (Bdry n × ℝ) := Set.univ ×ˢ Set.Ioi 0

/-- The partial derivative `∂_{x_n} f (x', x_n)` in the last variable. -/
noncomputable def partialLast {n : ℕ} (f : Bdry n × ℝ → ℝ) (p : Bdry n × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (p.1, t)) p.2

/-- `v ∈ H^{1/2}((0,∞); L²(ℝ^{n-1}))`: `v ∈ L²(Ω)` and the Gagliardo–Slobodeckij seminorm
`∫_0^∞ ∫_0^∞ ‖v(·,s) - v(·,t)‖²_{L²(ℝ^{n-1})} / |s - t|^{1 + 2·(1/2)} ds dt` is finite. -/
def MemHalfSobolevL2 (n : ℕ) (v : Bdry n × ℝ → ℝ) : Prop :=
  MemLp v 2 (volume.restrict (halfSpace n)) ∧
    (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ x : Bdry n, ‖v (x, s) - v (x, t)‖ₑ ^ 2) / ‖s - t‖ₑ ^ 2) < ⊤

/-- `M` is the value of the middle term `∫_Ω (∂_{x_n} v, v) φ`, the distribution `∂_{x_n} v` paired
with `v φ` through forward difference quotients: for small `h > 0` the integrals
`∫_Ω (v(x', x_n + h) - v(x', x_n))/h · v(x', x_n) φ(x', x_n) dx` exist, and they tend to `M`
as `h → 0+`. -/
def IsMiddleTerm (n : ℕ) (v φ : Bdry n × ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Integrable (fun p : Bdry n × ℝ => (v (p.1, p.2 + h) - v p) / h * v p * φ p)
        (volume.restrict (halfSpace n))) ∧
    Filter.Tendsto
      (fun h : ℝ => ∫ p in halfSpace n, (v (p.1, p.2 + h) - v p) / h * v p * φ p)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds M)

/-- `g = v(·,0)` is the boundary trace of `v`: `g` is measurable and `v(·,t) → g` in `L²_loc(ℝ^{n-1})`
as `t → 0+`, i.e. for every compact `K` and `ε > 0` there is `δ > 0` with
`∫_K |v(x',t) - g(x')|² dx' < ε` for almost every `t ∈ (0, δ)`. -/
def IsBoundaryTrace (n : ℕ) (v : Bdry n × ℝ → ℝ) (g : Bdry n → ℝ) : Prop :=
  AEStronglyMeasurable g volume ∧
    ∀ K : Set (Bdry n), IsCompact K → ∀ ε : ENNReal, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)),
        (∫⁻ x in K, ‖v (x, t) - g x‖ₑ ^ 2) < ε

/-- The almost Green formula holds for `v` and `φ`: the trace `g = v(·,0)` and the middle term
`M = ∫_Ω (∂_{x_n} v, v) φ` exist, `g² φ(·,0)` is integrable and
`(1/2) ∫_Ω v² ∂_{x_n} φ = - M - (1/2) ∫_{ℝ^{n-1}} g² φ(·,0)`. -/
def GreenFormulaHolds (n : ℕ) (v φ : Bdry n × ℝ → ℝ) : Prop :=
  ∃ (g : Bdry n → ℝ) (M : ℝ),
    IsBoundaryTrace n v g ∧ IsMiddleTerm n v φ M ∧
    Integrable (fun x : Bdry n => g x ^ 2 * φ (x, 0)) ∧
    (1 / 2 : ℝ) * ∫ p in halfSpace n, v p ^ 2 * partialLast φ p =
      - M - (1 / 2 : ℝ) * ∫ x : Bdry n, g x ^ 2 * φ (x, 0)

/-- The asker's claim: for `v ∈ L²(Ω) ∩ H^{1/2}((0,+∞), L²(ℝ^{n-1}))` and every smooth `φ` with
compact support, the almost Green formula holds. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ v : Bdry n × ℝ → ℝ,
        MemLp v 2 (volume.restrict (halfSpace n)) → MemHalfSobolevL2 n v →
        ∀ φ : Bdry n × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          GreenFormulaHolds n v φ := by
  sorry

end OMA.S_mo_156542

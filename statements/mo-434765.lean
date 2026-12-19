import Mathlib

/-!
# Positive radial function with compactly supported Fourier transform

Source: https://mathoverflow.net/questions/434765
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Let `G` be a non-compact semisimple Lie group with finite center ("for example `SL₂(ℝ)`"), `K` a maximal
compact subgroup, radial = bi-`K`-invariant, `φ_r` (`r ∈ 𝔞*`) the spherical functions and
`f̂(r) = ∫_G f(g) φ_r(g) dg` the spherical Fourier transform. The asker wants a positive non-zero radial
function with smooth compactly supported spherical transform, and "more precisely" for each `ε` such a
function `h` that is strictly larger than `1_{B(ε)}` with `‖h‖₁ ≪ vol_G(B(ε))` uniformly in `ε`.

## The formal statement

The asker's claim is made for every such `G`; it is stated here for `G = SL₂(ℝ)`, the asker's own example
(Mathlib has no structure theory of general semisimple Lie groups: maximal compact subgroups, Iwasawa
decomposition, spherical functions). Since the claim is universal in `G`, a refutation for `SL₂(ℝ)` refutes it.

* `K = SO(2) = {k ∈ SL₂(ℝ) | kᵀ k = 1}` (a maximal compact subgroup), `A = {diag(e^t, e^{-t})}`,
  `N = {(1 x; 0 1)}`, `𝔞 ≅ ℝ` via `diag(t, -t) ↦ t` and `𝔞* ≅ ℝ`.  The positive root is `2t`, so `ρ = 1`.
* Iwasawa projection: `g = k · diag(e^{H(g)}, e^{-H(g)}) · n` with `k ∈ K`, `n ∈ N`; the first column of `g` is
  `k (e^{H(g)}, 0)ᵀ`, so `H(g) = log ‖g e₁‖ = log √(g₀₀² + g₁₀²)` (`iwasawaH`).
* Harish-Chandra's spherical function `φ_r(g) = ∫_K e^{(i r - ρ)(H(g k))} dk`, with `dk = dθ / 2π` on
  `K = {k_θ}` (`spherical`).
* `dg` is a Haar measure on `G` (every normalisation is allowed: the claim is invariant under scaling).
* `B(ε)` is the `ε`-ball around the identity of the symmetric space `G/K = ℍ`, i.e. the bi-`K`-invariant set
  `{g | d_ℍ(g · i, i) < ε}` (hyperbolic distance of `ℍ`).  This is the ball relevant for radial functions.
* "uniformly in `ε`": there are `ε₀ > 0` and `C > 0` with the bound for all `0 < ε < ε₀`.
* "strictly larger than `1_{B(ε)}`": `1_{B(ε)}(g) < h(g)` for every `g`; in particular `h` is positive and
  non-zero.  `‖h‖₁` requires `h ∈ L¹(G)`.
* smooth: `C^∞` as a function `ℝ = 𝔞* → ℂ`.
-/

namespace OMA.S_mo_434765

open MeasureTheory

/-- The group `G = SL₂(ℝ)`, with Mathlib's topology (subspace of the `2 × 2` real matrices). -/
abbrev G : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The Borel σ-algebra on `G`. -/
instance : MeasurableSpace G := borel G

instance : BorelSpace G := ⟨rfl⟩

/-- `k` lies in the maximal compact subgroup `K = SO(2) = {k ∈ SL₂(ℝ) | kᵀ k = 1}`. -/
def InK (k : G) : Prop :=
  (k : Matrix (Fin 2) (Fin 2) ℝ).transpose * (k : Matrix (Fin 2) (Fin 2) ℝ) = 1

/-- A function on `G` is radial if it is bi-`K`-invariant. -/
def Radial (f : G → ℝ) : Prop :=
  ∀ k₁ k₂ g : G, InK k₁ → InK k₂ → f (k₁ * g * k₂) = f g

/-- The rotation `k_θ ∈ K = SO(2)`. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The Iwasawa projection `H : G → 𝔞 ≅ ℝ`, `g ∈ K · diag(e^{H g}, e^{-H g}) · N`, i.e.
`H g = log ‖g e₁‖`. -/
noncomputable def iwasawaH (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.log (Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2))

/-- Harish-Chandra's spherical function `φ_r(g) = ∫_K e^{(i r - ρ)(H(g k))} dk` for `r ∈ 𝔞* ≅ ℝ`,
with `ρ = 1` and `dk = dθ / 2π`. -/
noncomputable def spherical (r : ℝ) (g : G) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp ((Complex.I * r - 1) * iwasawaH ((g : Matrix (Fin 2) (Fin 2) ℝ) * rot θ))

/-- The spherical Fourier transform `f̂(r) = ∫_G f(g) φ_r(g) dg`. -/
noncomputable def sphericalTransform (μ : Measure G) (f : G → ℝ) (r : ℝ) : ℂ :=
  ∫ g, (f g : ℂ) * spherical r g ∂μ

/-- The `ε`-ball around the identity: `B(ε) = {g ∈ G | d_ℍ(g · i, i) < ε}`. -/
def ball (ε : ℝ) : Set G :=
  {g | dist (g • UpperHalfPlane.I) UpperHalfPlane.I < ε}

/-- The asker's claim for `G = SL₂(ℝ)`: uniformly in small `ε`, there is a radial `h > 1_{B(ε)}` in `L¹(G)`
whose spherical Fourier transform is smooth with compact support and with `‖h‖₁ ≤ C vol(B(ε))`. -/
theorem main : ∀ μ : Measure G, μ.IsHaarMeasure →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ h : G → ℝ, Radial h ∧
        (∀ g : G, (ball ε).indicator (fun _ => (1 : ℝ)) g < h g) ∧
        Integrable h μ ∧
        ContDiff ℝ (⊤ : ℕ∞) (sphericalTransform μ h) ∧
        HasCompactSupport (sphericalTransform μ h) ∧
        ∫⁻ g, ‖h g‖ₑ ∂μ ≤ ENNReal.ofReal C * μ (ball ε) := by
  sorry

end OMA.S_mo_434765

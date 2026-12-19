import Mathlib

/-!
# Distribution of this integral of Fourier multiplier

Source: https://mathoverflow.net/questions/479441
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The claim (Barashkov–Gubinelli 2019, Section 2)

`Λ = (ℝ/(2πLℤ))^d`, `ϑ` = centred Gaussian measure with covariance `(1-Δ)^{-1}`, `X` a cylindrical
Brownian motion on `L²(Λ)`, `ρ ∈ C_c^∞(ℝ_+,ℝ_+)` with `ρ(0) = 1`, `ρ_t(x) = ρ(⟨x⟩/t)`,
`σ_t(x) = (2 ρ̇_t(x) ρ_t(x))^{1/2}` (`ρ̇` = derivative in `t`), `⟨x⟩ = (1+|x|²)^{1/2}`. Claim: for every
`t > 0` the law of `Y_t = ∫_0^t ⟨D⟩^{-1} σ_s(D) dX_s` is `(ρ_t(D))_* ϑ`.

## Encoding (Fourier coordinates, as in the question)

* Frequencies: `n ∈ (L⁻¹ℤ)^d` is written `n = freq L k = k / L` with `k : Fin d → ℤ`.
* We use the real trigonometric orthonormal basis `(e_k)_{k ∈ ℤ^d}` of `L²(Λ; ℝ)`:
  `e_0 = |Λ|^{-1/2}`, and for `k` in a fixed half-lattice `e_k = (2/|Λ|)^{1/2} cos(⟨k/L, ·⟩)`,
  `e_{-k} = (2/|Λ|)^{1/2} sin(⟨k/L, ·⟩)`. Then `-Δ e_k = |k/L|² e_k`, and every Fourier multiplier
  `g(D)` with a symbol depending only on `|x|` (all symbols here) acts by `g(D) e_k = g(k/L) e_k`.
  (This is the real form of the question's `X_t = |Λ|^{-1/2} Σ_n e^{i⟨n,·⟩} B^n_t`: for real `X`,
  `B^{-n} = conj B^n`, and real and imaginary parts give the coordinates below.)
  A distribution on `Λ` is identified with its coefficient family `(⟨u, e_k⟩)_k ∈ ℝ^{ℤ^d}` (product
  σ-algebra); laws of random distributions are compared through these coordinates.
* Cylindrical Brownian motion `X` ⇔ its coordinates `β k = ⟨X, e_k⟩` are independent standard real
  Brownian motions (Mathlib's `IsBrownianReal`, independence of the path-valued maps).
* `Y_t` has coordinates `⟨Y_t, e_k⟩ = ∫_0^t ⟨k/L⟩^{-1} σ_s(k/L) dβ^k_s`. The stochastic integral of a
  deterministic (continuous) integrand is the limit in probability of the left Riemann sums along the
  uniform partitions of `[0,t]` (`IsStochasticIntegral`). We assert that these integrals exist and that
  any such family has the claimed law.
* `ϑ` in coordinates is the product of `N(0, (1+|k/L|²)^{-1})` (eigenvalues of `(1-Δ)^{-1}`), and
  `ρ_t(D)` acts by `u ↦ (k ↦ ρ_t(k/L) u_k)`.
* `ρ_t(x) := ρ(x/t)` in the question needs a scalar argument (`ρ` is a function on `ℝ_+`); we use
  `ρ_t(x) = ρ(⟨x⟩/t)`, the Barashkov–Gubinelli convention, under which `ρ_t(x) → 0` as `t → 0` at every
  mode. (With `|x|/t` one would have `ρ_t(0) = 1` and `σ_t(0) = 0` for all `t`, so the zero Fourier
  mode of `Y_t` would vanish identically while that of `(ρ_t(D))_*ϑ` is `N(0,1)`, and `Law(Y_∞) = ϑ`
  would fail.)
* `σ_t` is a real square root, so the question implicitly requires `2 ρ̇_t ρ_t ≥ 0` (i.e. `ρ`
  non-increasing); this is the hypothesis `hσ`. `t > 0` because `ρ_t` is only defined for `t > 0`.
-/

namespace OMA.S_mo_479441

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

universe u

/-- The Japanese bracket `⟨x⟩ = (1 + |x|²)^{1/2}` for `x ∈ ℝ^d`. -/
noncomputable def bracket {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (1 + ∑ i, x i ^ 2)

/-- The frequency `n = k / L ∈ (L⁻¹ℤ)^d` attached to `k ∈ ℤ^d`. -/
noncomputable def freq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) : Fin d → ℝ := fun i => (k i : ℝ) / L

/-- `ρ_t(x) = ρ(⟨x⟩ / t)`. -/
noncomputable def rhoT {d : ℕ} (ρ : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ := ρ (bracket x / t)

/-- `ρ̇_t(x) = ∂_t ρ_t(x)`. -/
noncomputable def rhoDot {d : ℕ} (ρ : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s => rhoT ρ s x) t

/-- `σ_t(x) = (2 ρ̇_t(x) ρ_t(x))^{1/2}`. -/
noncomputable def sigmaT {d : ℕ} (ρ : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (2 * rhoDot ρ t x * rhoT ρ t x)

/-- Left Riemann sum of `∫_0^t f(s) dB_s` along the uniform partition of `[0,t]` into `N` pieces. -/
noncomputable def riemannSum {Ω : Type u} (f : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N,
    f ((i : ℝ) * t / N) * (B ((i + 1 : ℝ≥0) * t / N) ω - B ((i : ℝ≥0) * t / N) ω)

/-- `Y` is the stochastic integral `∫_0^t f(s) dB_s` of the deterministic integrand `f`:
the limit in probability of the left Riemann sums along the uniform partitions of `[0,t]`. -/
def IsStochasticIntegral {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (Y : Ω → ℝ) : Prop :=
  TendstoInMeasure P (fun N => riemannSum f B t N) atTop Y

/-- `ϑ`, the centred Gaussian measure with covariance `(1-Δ)^{-1}`, in the coordinates `(⟨u, e_k⟩)_k`:
independent `N(0, (1 + |k/L|²)^{-1})` coordinates. -/
noncomputable def theta (d : ℕ) (L : ℝ) : Measure ((Fin d → ℤ) → ℝ) :=
  Measure.infinitePi (fun k => gaussianReal 0 (Real.toNNReal (1 + ∑ i, freq L k i ^ 2)⁻¹))

/-- The Fourier multiplier `g(D)` in the coordinates `(⟨u, e_k⟩)_k`. -/
noncomputable def fourierMultiplier {d : ℕ} (L : ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  fun k => g (freq L k) * u k

/-- The integrand of the `k`-th coordinate of `Y_t`: `s ↦ ⟨n⟩^{-1} σ_s(n)` with `n = k / L`. -/
noncomputable def integrand {d : ℕ} (L : ℝ) (ρ : ℝ → ℝ) (k : Fin d → ℤ) (s : ℝ) : ℝ :=
  (bracket (freq L k))⁻¹ * sigmaT ρ s (freq L k)

theorem main :
    ∀ (d : ℕ) (L : ℝ), 0 < L →
    ∀ (ρ : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ici 0) → (∀ r, 0 ≤ r → 0 ≤ ρ r) →
      (∃ R : ℝ, ∀ r, R ≤ r → ρ r = 0) → ρ 0 = 1 →
      (∀ s : ℝ, 0 < s → ∀ x : Fin d → ℝ, 0 ≤ 2 * rhoDot ρ s x * rhoT ρ s x) →
    ∀ (t : ℝ≥0), 0 < t →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (β : (Fin d → ℤ) → ℝ≥0 → Ω → ℝ),
      (∀ k, IsBrownianReal (β k) P) → iIndepFun (fun k ω => fun s => β k s ω) P →
      (∃ Y : (Fin d → ℤ) → Ω → ℝ,
        ∀ k, IsStochasticIntegral P (integrand L ρ k) (β k) t (Y k)) ∧
      ∀ Y : (Fin d → ℤ) → Ω → ℝ,
        (∀ k, IsStochasticIntegral P (integrand L ρ k) (β k) t (Y k)) →
        HasLaw (fun ω k => Y k ω) ((theta d L).map (fourierMultiplier L (rhoT ρ t))) P := by
  sorry

end OMA.S_mo_479441

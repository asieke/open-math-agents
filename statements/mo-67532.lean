import Mathlib

/-!
# Atiyah--Singer for the Complex Projective Line

Source: https://mathoverflow.net/questions/67532
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

The question: for the Dirac–Dolbeault operator on `CP^1`,
`Index(∂̄ + ∂̄*) = (1/2) ∫_{CP^1} ch₁(T(CP^1))`; the asker wants a direct explanation of why this holds.

Model: `CP^1 = ℂ ∪ {∞}` with the charts `z` (on `ℂ`) and `w = 1/z` (near `∞`). Smooth functions and smooth
`(0,1)`-forms on `CP^1` are written in the chart `z`, with the condition that they are smooth in the chart `w`
too. On a Riemann surface `Ω^{0,2} = 0` and `∂̄*` vanishes on `Ω^{0,0}`, so `∂̄ + ∂̄* : Ω^{0,even} → Ω^{0,odd}` is
`∂̄ : Ω^{0,0} → Ω^{0,1}`; its index is `dim ker - dim coker`. The Chern number is computed by Chern–Weil theory
with the Fubini–Study hermitian metric on `T(CP^1)` (the integral of the Chern form does not depend on the
metric); `ch₁ = c₁` for a line bundle, and the point `∞` has measure zero.
-/

namespace OMA.S_mo_67532

open Complex MeasureTheory

/-- Wirtinger derivative `∂f/∂z̄ = (1/2)(∂f/∂x + i ∂f/∂y)`. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- Wirtinger derivative `∂f/∂z = (1/2)(∂f/∂x - i ∂f/∂y)`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- `Ω^{0,0}(CP^1)`: smooth functions on `CP^1 = ℂ ∪ {∞}`, written in the chart `z`; smoothness at `∞`
means smoothness in the chart `w = 1/z`. -/
def smoothFn : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∃ F : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ w : ℂ, w ≠ 0 → F w = f w⁻¹}
  zero_mem' := ⟨contDiff_const, 0, contDiff_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, F, hF, hFf⟩ ⟨hg, G, hG, hGg⟩
    exact ⟨hf.add hg, F + G, hF.add hG, fun w hw => by simp [hFf w hw, hGg w hw]⟩
  smul_mem' := by
    rintro c f ⟨hf, F, hF, hFf⟩
    exact ⟨hf.const_smul c, c • F, hF.const_smul c, fun w hw => by simp [hFf w hw]⟩

/-- `Ω^{0,1}(CP^1)`: smooth `(0,1)`-forms `a(z) dz̄` on `CP^1`; in the chart `w = 1/z` the form reads
`a(1/w) d(1/w̄) = -a(1/w)/w̄² dw̄`, whose coefficient must be smooth too. -/
def form01 : Submodule ℂ (ℂ → ℂ) where
  carrier := {a | ContDiff ℝ (⊤ : ℕ∞) a ∧
    ∃ b : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b ∧
      ∀ w : ℂ, w ≠ 0 → b w = -a w⁻¹ / (starRingEnd ℂ w) ^ 2}
  zero_mem' := ⟨contDiff_const, 0, contDiff_const, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, F, hF, hFf⟩ ⟨hg, G, hG, hGg⟩
    exact ⟨hf.add hg, F + G, hF.add hG, fun w hw => by
      simp only [Pi.add_apply, hFf w hw, hGg w hw]; ring⟩
  smul_mem' := by
    rintro c f ⟨hf, F, hF, hFf⟩
    exact ⟨hf.const_smul c, c • F, hF.const_smul c, fun w hw => by
      simp only [Pi.smul_apply, smul_eq_mul, hFf w hw]; ring⟩

/-- The Dolbeault operator `∂̄ : Ω^{0,0}(CP^1) → Ω^{0,1}(CP^1)`, `f ↦ (∂f/∂z̄) dz̄`. -/
noncomputable def dolbeault : smoothFn →ₗ[ℂ] form01 where
  toFun f := ⟨dbar f.1, by
    obtain ⟨hf, F, hF, hFf⟩ := f.2
    have key : ∀ (g : ℂ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (dbar g) := by
      intro g hg
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
      unfold dbar
      exact contDiff_const.mul ((h1.clm_apply contDiff_const).add
        (contDiff_const.mul (h1.clm_apply contDiff_const)))
    refine ⟨key _ hf, dbar F, key _ hF, fun w hw => ?_⟩
    have hev : F =ᶠ[nhds w] fun v => f.1 v⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv using hFf v hv
    have hinv : HasFDerivAt (fun v : ℂ => v⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) w := by
      simpa using (hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ
    have hfd : DifferentiableAt ℝ f.1 w⁻¹ :=
      (hf.differentiable (by simp)).differentiableAt
    have hcomp := hfd.hasFDerivAt.comp w hinv
    have hD : fderiv ℝ F w = (fderiv ℝ f.1 w⁻¹).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) := by
      rw [hev.fderiv_eq]; exact hcomp.fderiv
    simp only [dbar, hD, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, one_mul]
    set L := fderiv ℝ f.1 w⁻¹
    set c : ℂ := -(w ^ 2)⁻¹
    have hlin : ∀ v : ℂ, L v = v.re • L 1 + v.im • L I := by
      intro v
      conv_lhs => rw [← Complex.re_add_im v]
      rw [map_add, show (v.im : ℂ) * I = v.im • I by simp, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
        L.map_smul, L.map_smul]
    rw [hlin c, hlin (I * c)]
    have hc : starRingEnd ℂ c = -(starRingEnd ℂ w ^ 2)⁻¹ := by simp [c]
    have hw' : starRingEnd ℂ w ≠ 0 := by simpa using hw
    rw [show -(1 / 2 * (L 1 + I * L I)) / starRingEnd ℂ w ^ 2 =
      starRingEnd ℂ c * (1 / 2 * (L 1 + I * L I)) by rw [hc]; field_simp]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    apply Complex.ext <;> simp <;> ring⟩
  map_add' f g := by
    obtain ⟨hf, -⟩ := f.2
    obtain ⟨hg, -⟩ := g.2
    have hf' : Differentiable ℝ f.1 := hf.differentiable (by simp)
    have hg' : Differentiable ℝ g.1 := hg.differentiable (by simp)
    ext z
    simp only [Submodule.coe_add, Pi.add_apply, dbar]
    rw [fderiv_add (hf' z) (hg' z)]
    simp; ring
  map_smul' c f := by
    obtain ⟨hf, -⟩ := f.2
    have hf' : Differentiable ℝ f.1 := hf.differentiable (by simp)
    ext z
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, dbar, RingHom.id_apply]
    rw [show (c • f.1) = fun v => c • f.1 v from rfl, fderiv_fun_const_smul (hf' z)]
    simp; ring

/-- The Fubini–Study hermitian metric on `T(CP^1)`: `|∂/∂z|² = 1/(1+|z|²)²`
(in the chart `w = 1/z` it reads `|∂/∂w|² = 1/(1+|w|²)²`). -/
noncomputable def fubiniStudy (z : ℂ) : ℝ := ((1 + ‖z‖ ^ 2) ^ 2)⁻¹

/-- Chern–Weil first Chern form `c₁(L, h) = (i/2π) ∂̄∂ log h` of a hermitian holomorphic line bundle,
for a metric `h = |e|²` of a local holomorphic frame `e`, written as a density against `dx ∧ dy`:
`c₁ = -(1/π) (∂² log h/∂z̄∂z) dx ∧ dy`. -/
noncomputable def chernForm (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  -(1 / Real.pi : ℂ) * dbar (dz fun ζ => ((Real.log (h ζ) : ℝ) : ℂ)) z

/-- Atiyah–Singer for `CP^1`: on a Riemann surface `Ω^{0,2} = 0` and `∂̄*` vanishes on `Ω^{0,0}`, so the
Dirac–Dolbeault operator `∂̄ + ∂̄* : Ω^{0,even} → Ω^{0,odd}` is `∂̄ : Ω^{0,0} → Ω^{0,1}`; its index is
`dim ker - dim coker`, and it equals `(1/2) ∫_{CP^1} ch₁(T CP^1)` (`ch₁ = c₁` for a line bundle; the
point `∞` has measure zero). -/
theorem main :
    FiniteDimensional ℂ (LinearMap.ker dolbeault) ∧
    FiniteDimensional ℂ (form01 ⧸ LinearMap.range dolbeault) ∧
    (Module.finrank ℂ (LinearMap.ker dolbeault) : ℂ) -
        (Module.finrank ℂ (form01 ⧸ LinearMap.range dolbeault) : ℂ) =
      (1 / 2 : ℂ) * ∫ z : ℂ, chernForm fubiniStudy z := by
  sorry

end OMA.S_mo_67532

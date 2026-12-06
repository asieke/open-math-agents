import OMAStatements.S_mo_243233
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open OMA.S_mo_243233 Filter Topology

lemma mo243233_F_eq (r p : ℝ) : F r p = |p| + r - 1 := by
  have : sInf ((fun b => b * p) '' Set.Icc (-1) 1) = -|p| := by
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨if 0 ≤ p then -1 else 1, ?_, ?_⟩
      · split_ifs <;> constructor <;> norm_num
      · split_ifs with h
        · simp [abs_of_nonneg h]
        · push_neg at h; simp [abs_of_neg h]
    · rintro _ ⟨b, hb, rfl⟩
      have h1 := abs_le.mpr ⟨hb.1, hb.2⟩
      have h2 : |b * p| ≤ |p| := by
        rw [abs_mul]; nlinarith [abs_nonneg p, abs_nonneg b]
      linarith [neg_abs_le (b * p)]
  unfold F
  rw [this]; ring

lemma mo243233_u_pos {x : ℝ} (hx : 0 < x) : HasDerivAt u (-Real.exp (-1 + x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1 + x)) x := by
    have := ((hasDerivAt_id x).const_add (-1)).exp.const_sub 1
    simpa using this
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [u, abs_of_pos (show (0:ℝ) < y from hy)]

lemma mo243233_u_neg {x : ℝ} (hx : x < 0) : HasDerivAt u (Real.exp (-1 - x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 - y)) (Real.exp (-1 - x)) x := by
    have := ((hasDerivAt_id x).const_sub (-1)).exp.const_sub 1
    simpa using this
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [u, abs_of_neg (show y < 0 from hy), sub_eq_add_neg]

lemma mo243233_nonzero {x : ℝ} (hx : x ≠ 0) (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ x)
    (h : IsLocalExtr (fun y => u y - φ y) x) : F (u x) (deriv φ x) = 0 := by
  rw [mo243233_F_eq]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hd := (mo243233_u_neg hneg).sub hφ.hasDerivAt
    have h0 := IsLocalExtr.hasDerivAt_eq_zero h hd
    have : deriv φ x = Real.exp (-1 - x) := by linarith
    rw [this, abs_of_pos (Real.exp_pos _)]
    simp only [u, abs_of_neg hneg]
    ring_nf
  · have hd := (mo243233_u_pos hpos).sub hφ.hasDerivAt
    have h0 := IsLocalExtr.hasDerivAt_eq_zero h hd
    have : deriv φ x = -Real.exp (-1 + x) := by linarith
    rw [this, abs_neg, abs_of_pos (Real.exp_pos _)]
    simp only [u, abs_of_pos hpos]
    ring

lemma mo243233_slope_right {φ : ℝ → ℝ} {p : ℝ} (hp : HasDerivAt φ p 0) :
    Tendsto (slope φ 0) (𝓝[>] (0:ℝ)) (𝓝 p) :=
  (hasDerivAt_iff_tendsto_slope.mp hp).mono_left
    (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))

lemma mo243233_slope_left {φ : ℝ → ℝ} {p : ℝ} (hp : HasDerivAt φ p 0) :
    Tendsto (slope φ 0) (𝓝[<] (0:ℝ)) (𝓝 p) :=
  (hasDerivAt_iff_tendsto_slope.mp hp).mono_left
    (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))

lemma mo243233_u_eq (y : ℝ) : u y = 1 - Real.exp (-1) * Real.exp |y| := by
  simp [u, Real.exp_add]

lemma mo243233_exp_upper {t : ℝ} (ht : 0 < t) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h1
  have h2 := Real.exp_pos t
  have h3 : (-t + 1) * Real.exp t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 h2.le
    rwa [inv_mul_cancel₀ h2.ne'] at this
  nlinarith

lemma mo243233_zero_sub (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0)
    (h : IsLocalMax (fun y => u y - φ y) 0) : |deriv φ 0| ≤ Real.exp (-1) := by
  have hp := hφ.hasDerivAt
  have hc := Real.exp_pos (-1)
  have hev : ∀ᶠ y in 𝓝 (0:ℝ), u y - φ y ≤ u 0 - φ 0 := h
  have key : ∀ᶠ y in 𝓝 (0:ℝ), φ y - φ 0 ≥ -(Real.exp (-1) * (Real.exp |y| - 1)) := by
    filter_upwards [hev] with y hy
    rw [mo243233_u_eq, mo243233_u_eq] at hy
    simp at hy
    nlinarith
  have hR : -Real.exp (-1) ≤ deriv φ 0 := by
    have hA : Tendsto (fun y : ℝ => -(Real.exp (-1) * Real.exp y)) (𝓝[>] (0:ℝ))
        (𝓝 (-Real.exp (-1))) := by
      have : Tendsto (fun y : ℝ => -(Real.exp (-1) * Real.exp y)) (𝓝 0)
          (𝓝 (-(Real.exp (-1) * Real.exp 0))) :=
        (continuous_const.mul Real.continuous_exp).neg.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hA (mo243233_slope_right hp) ?_
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    have hy0 : (0:ℝ) < y := hy0
    rw [abs_of_pos hy0] at hy
    have e := mo243233_exp_upper hy0
    rw [slope_def_field, sub_zero, le_div_iff₀ hy0]
    nlinarith
  have hL : deriv φ 0 ≤ Real.exp (-1) := by
    have hA : Tendsto (fun y : ℝ => Real.exp (-1) * Real.exp (-y)) (𝓝[<] (0:ℝ))
        (𝓝 (Real.exp (-1))) := by
      have : Tendsto (fun y : ℝ => Real.exp (-1) * Real.exp (-y)) (𝓝 0)
          (𝓝 (Real.exp (-1) * Real.exp (-0))) :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (mo243233_slope_left hp) hA ?_
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    have hy0 : y < 0 := hy0
    rw [abs_of_neg hy0] at hy
    have e := mo243233_exp_upper (neg_pos.mpr hy0)
    rw [slope_def_field, sub_zero, div_le_iff_of_neg hy0]
    nlinarith
  exact abs_le.mpr ⟨hR, hL⟩

lemma mo243233_zero_super (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0)
    (h : IsLocalMin (fun y => u y - φ y) 0) : False := by
  have hp := hφ.hasDerivAt
  have hc := Real.exp_pos (-1)
  have hev : ∀ᶠ y in 𝓝 (0:ℝ), u 0 - φ 0 ≤ u y - φ y := h
  have key : ∀ᶠ y in 𝓝 (0:ℝ), φ y - φ 0 ≤ -(Real.exp (-1) * |y|) := by
    filter_upwards [hev] with y hy
    rw [mo243233_u_eq, mo243233_u_eq] at hy
    simp at hy
    have := Real.add_one_le_exp |y|
    nlinarith
  have hR : deriv φ 0 ≤ -Real.exp (-1) := by
    refine le_of_tendsto_of_tendsto (mo243233_slope_right hp) tendsto_const_nhds ?_
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    have hy0 : (0:ℝ) < y := hy0
    rw [abs_of_pos hy0] at hy
    rw [slope_def_field, sub_zero, div_le_iff₀ hy0]
    nlinarith
  have hL : Real.exp (-1) ≤ deriv φ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (mo243233_slope_left hp) ?_
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    have hy0 : y < 0 := hy0
    rw [abs_of_neg hy0] at hy
    rw [slope_def_field, sub_zero, le_div_iff_of_neg hy0]
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Continuous u := by
      unfold u
      fun_prop
    exact this.continuousOn
  · simp [u]
  · simp [u]
  · intro x hx φ hφ h
    by_cases hx0 : x = 0
    · subst hx0
      have := mo243233_zero_sub φ hφ h
      rw [mo243233_F_eq, mo243233_u_eq]
      simp
      linarith
    · exact (mo243233_nonzero hx0 φ hφ (show IsLocalExtr _ _ from Or.inr h)).le
  · intro x hx φ hφ h
    by_cases hx0 : x = 0
    · subst hx0
      exact (mo243233_zero_super φ hφ h).elim
    · exact (mo243233_nonzero hx0 φ hφ (show IsLocalExtr _ _ from Or.inl h)).ge

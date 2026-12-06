import OMAStatements.S_mo_421001
import Mathlib

open OMA.S_mo_421001 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  have hAd : ∀ t, HasDerivAt (A a) (a t) t := fun t =>
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous (A a) := continuous_iff_continuousAt.2 fun t => (hAd t).continuousAt
  set g : ℝ → ℝ := fun s => Real.exp (C * A a s) with hg_def
  have hgc : Continuous g := by
    simp only [hg_def]; fun_prop
  have hgd : ∀ t, HasDerivAt g (g t * (C * a t)) t := fun t => by
    have := ((hAd t).const_mul C).exp
    simpa [hg_def] using this
  have hFeq : F C T a = fun t => -(∫ s in T..t, g s) := by
    funext t; simp only [F, hg_def]; rw [intervalIntegral.integral_symm]
  have hFd : ∀ t, HasDerivAt (F C T a) (-(g t)) t := fun t => by
    rw [hFeq]; exact (hgc.integral_hasStrictDerivAt T t).hasDerivAt.neg
  have hFc : Continuous (F C T a) := continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  have hFpos : ∀ t, t < T → 0 < F C T a t := fun t ht => by
    simp only [F]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hgc.intervalIntegrable _ _) (fun x _ => Real.exp_pos _) ht
  have hFT : F C T a T = 0 := by simp [F]
  have hXeq : X C T a = fun t => g t / (C * F C T a t) := rfl
  refine ⟨fun t ht => ?_, ?_⟩
  · have hne : C * F C T a t ≠ 0 := (mul_pos hC (hFpos t ht)).ne'
    have := (hgd t).div ((hFd t).const_mul C) hne
    rw [hXeq]
    refine this.congr_deriv ?_
    have hF0 : F C T a t ≠ 0 := (hFpos t ht).ne'
    have hC0 : C ≠ 0 := hC.ne'
    field_simp
    ring
  · rw [hXeq]
    have h1 : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun t => C * F C T a t) (𝓝 T) (𝓝 (C * F C T a T)) :=
          (hFc.const_mul C).continuousAt.tendsto
        rw [hFT, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hFpos t ht)
    have h3 := h1.pos_mul_atTop (Real.exp_pos _) (tendsto_inv_nhdsGT_zero.comp h2)
    simpa [div_eq_mul_inv] using h3

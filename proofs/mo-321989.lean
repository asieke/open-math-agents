import OMAStatements.S_mo_321989
import Mathlib

lemma OMA.mo321989_d1 (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hd (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv

lemma OMA.mo321989_d1' (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t y : ℝ) :
    deriv (fun z => f (t, z)) y = fderiv ℝ f (t, y) (0, 1) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  exact ((hd (t, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv

lemma OMA.mo321989_d2 (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    deriv (fun y => deriv (fun z => f (t, z)) y) x
      = fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (0, 1) := by
  have e : (fun y => deriv (fun z => f (t, z)) y) = fun y => fderiv ℝ f (t, y) (0, 1) := by
    funext y; exact OMA.mo321989_d1' f hf t y
  rw [e]
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := hF.differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have h2 := (hd (t, x)).hasFDerivAt.comp_hasDerivAt x h1
  have h3 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x h2
  exact h3.deriv

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, hzero, -, heq⟩
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hF.continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hF.continuous_fderiv (by norm_num)
  let G : ℝ → ℝ := fun t => 4 * fderiv ℝ f (t, 0) (1, 0) *
    fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1)
  have hG : Continuous G := by
    have a : Continuous fun t : ℝ => (t, (0:ℝ)) := continuous_id.prodMk continuous_const
    have b : Continuous fun t : ℝ => fderiv ℝ f (t, 0) (1, 0) :=
      (hc1.comp a).clm_apply continuous_const
    have c : Continuous fun t : ℝ => fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1) :=
      ((hc2.comp a).clm_apply continuous_const).clm_apply continuous_const
    exact (continuous_const.mul b).mul c
  have hset : Set.Ico 0 T ⊆ {t | G t = 1} := by
    intro t ht
    have := heq t ht 0 (by norm_num)
    rw [OMA.mo321989_d1 f hf, OMA.mo321989_d2 f hf] at this
    exact this
  have hcl : closure (Set.Ico 0 T) ⊆ {t | G t = 1} :=
    (isClosed_eq hG continuous_const).closure_subset_iff.mpr hset
  rw [closure_Ico hT.ne] at hcl
  have hGT : G T = 1 := hcl ⟨hT.le, le_rfl⟩
  have hh : deriv (fun y => deriv (fun z => f (T, z)) y) 0 = 0 := by
    have hev : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds 0] fun _ => 0 := by
      have hmem : Set.Ioo (-1:ℝ) 1 ∈ nhds (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hmem] with y hy
      have : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact hzero z hz
      rw [this.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  rw [OMA.mo321989_d2 f hf] at hh
  have : G T = 0 := by simp only [G]; rw [hh]; ring
  linarith

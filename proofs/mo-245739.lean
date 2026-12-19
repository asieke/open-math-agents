import OMAStatements.S_mo_245739

/-!
# mo-245739: band-limited minorant and majorant of e^{-x} 1_{x >= 0} (Wiener-Ikehara lemma)

K = |FT window|^2 / mass is a nonnegative kernel of mass 1 whose Fourier transform (window autocorrelation)
vanishes for |t| >= 4; K_L(x) = L K(L x).  With m = mass of K_L on [-d, d]:
  f+ = e^{2d}/m (K_L * g(. + d)) >= g,
  f- = e^{-2d} (K_L * g(. - d) - (K_L 1_{|y| > d}) * f+(. - d)) <= g,
both band-limited (convolutions with a band-limited factor), with integrals e^{2d}/m and e^{-2d} - (1-m)/m.
-/

open MeasureTheory FourierTransform Complex Convolution Filter Topology OMA.S_mo_245739

namespace OMA.P_mo_245739

/-! ## The construction -/

/-- A fixed smooth window: `1` on `[-1, 1]`, supported in `(-2, 2)`, values in `[0, 1]`. -/
noncomputable def window : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The power spectrum `|ŵ(x)|²` of the window (nonnegative, band-limited). -/
noncomputable def powerSpec (x : ℝ) : ℝ := ‖𝓕 (fun y : ℝ => ((window y : ℝ) : ℂ)) x‖ ^ 2

/-- The kernel: the power spectrum normalised to total mass `1`. -/
noncomputable def kernel (x : ℝ) : ℝ := (∫ y, powerSpec y)⁻¹ * powerSpec x

/-- The dilated kernel `K_L(x) = L K(L x)`. -/
noncomputable def kernelL (L x : ℝ) : ℝ := L * kernel (L * x)

/-- The mass of `K_L` on `[-δ, δ]`. -/
noncomputable def innerMass (δ L : ℝ) : ℝ := ∫ y in Set.Icc (-δ) δ, kernelL L y

/-- The majorant: `f₊ = e^{2δ} / m · (K_L ⋆ g(· + δ))` with `g(x) = e^{-x} 1_{x ≥ 0}`. -/
noncomputable def fPlus (δ L x : ℝ) : ℝ :=
  Real.exp (2 * δ) / innerMass δ L * ∫ y, kernelL L y * expNegClosed (x - y + δ)

/-- The minorant: `f₋ = e^{-2δ} · (K_L ⋆ g(· - δ) - (K_L 1_{|y| > δ}) ⋆ f₊(· - δ))`. -/
noncomputable def fMinus (δ L x : ℝ) : ℝ :=
  Real.exp (-(2 * δ)) * ((∫ y, kernelL L y * expNegOpen (x - y - δ)) -
    ∫ y in (Set.Icc (-δ) δ)ᶜ, kernelL L y * fPlus δ L (x - y - δ))

/-! ## The window and its power spectrum -/

noncomputable def ψ : ℝ → ℂ := fun y : ℝ => ((window y : ℝ) : ℂ)
noncomputable def ψt (x : ℝ) : ℂ := ψ (-x)

lemma powerSpec_eq (x : ℝ) : powerSpec x = ‖𝓕 ψ x‖ ^ 2 := rfl

lemma ψ_cs : HasCompactSupport ψ := by
  have := window.hasCompactSupport
  exact this.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

lemma ψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
  unfold ψ
  exact ofRealCLM.contDiff.comp (window.contDiff (n := (⊤ : ℕ∞)))

lemma ψ_int : Integrable ψ := ψ_smooth.continuous.integrable_of_hasCompactSupport ψ_cs

lemma ψt_int : Integrable ψt := by
  unfold ψt; exact ψ_int.comp_neg

noncomputable def ψS : SchwartzMap ℝ ℂ := ψ_cs.toSchwartzMap ψ_smooth

lemma Ψ_eq : 𝓕 ψ = ⇑(𝓕 ψS : SchwartzMap ℝ ℂ) := by
  rw [SchwartzMap.fourier_coe]; rfl

lemma conj_fourier (x : ℝ) : (starRingEnd ℂ) (𝓕 ψ x) = 𝓕 ψt x := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_conj]
  unfold ψt
  rw [← integral_neg_eq_self]
  congr 1; ext v
  simp [ψ, Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

noncomputable def φ : ℝ → ℂ := ψ ⋆[ContinuousLinearMap.mul ℂ ℂ] ψt

lemma K1_eq (x : ℝ) : ((powerSpec x : ℝ) : ℂ) = 𝓕 φ x := by
  unfold φ
  rw [Real.fourier_mul_convolution_eq ψ_int ψt_int, ← conj_fourier, powerSpec_eq,
    Complex.mul_conj']
  push_cast; rfl

lemma Ψ_bdd : ∃ C, ∀ x, ‖𝓕 ψ x‖ ≤ C :=
  ⟨SchwartzMap.seminorm ℝ 0 0 (𝓕 ψS : SchwartzMap ℝ ℂ), fun x => by
    rw [Ψ_eq]; exact SchwartzMap.norm_le_seminorm ℝ _ x⟩

lemma Ψ_int : Integrable (𝓕 ψ) := by
  rw [Ψ_eq]; exact (𝓕 ψS : SchwartzMap ℝ ℂ).integrable

lemma K1_int : Integrable powerSpec := by
  obtain ⟨C, hC⟩ := Ψ_bdd
  have h1 : Integrable (fun x => ‖𝓕 ψ x‖) := Ψ_int.norm
  have : Integrable (fun x => ‖𝓕 ψ x‖ * ‖𝓕 ψ x‖) :=
    h1.bdd_mul (c := C) h1.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa using hC x)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [powerSpec_eq, sq]

lemma φ_cont : Continuous φ := by
  unfold φ
  exact HasCompactSupport.continuous_convolution_left _ ψ_cs ψ_smooth.continuous
    ψt_int.locallyIntegrable

lemma φ_int : Integrable φ := ψ_int.integrable_convolution _ ψt_int

lemma fourier_K1 (t : ℝ) : 𝓕 (fun x => ((powerSpec x : ℝ) : ℂ)) t = φ (-t) := by
  have h : (fun x => ((powerSpec x : ℝ) : ℂ)) = 𝓕 φ := funext K1_eq
  have hint : Integrable (𝓕 φ) := by
    rw [← h]; exact K1_int.ofReal
  rw [h]
  have := Real.fourierInv_eq_fourier_neg (𝓕 φ) (-t)
  rw [neg_neg] at this
  rw [← this, Continuous.fourierInv_fourier_eq φ_cont φ_int hint]

lemma bb_zero {u : ℝ} (hu : 2 ≤ |u|) : window u = 0 := by
  have : u ∉ Function.support window := by
    rw [window.support_eq]; simp [window]; linarith
  simpa using this

lemma φ_vanish (s : ℝ) (hs : 4 ≤ |s|) : φ s = 0 := by
  unfold φ
  rw [convolution_def]
  have : ∀ u : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (ψ u) (ψt (s - u)) = 0 := by
    intro u
    simp only [ContinuousLinearMap.mul_apply', ψt, ψ]
    rcases le_or_gt 2 |u| with h | h
    · simp [bb_zero h]
    · have : 2 ≤ |-(s - u)| := by
        rw [abs_neg]
        have := abs_sub_abs_le_abs_sub s u
        linarith
      rw [bb_zero this]; simp
  simp [this]

lemma fourier_zero_eq (h : ℝ → ℂ) : 𝓕 h 0 = ∫ x, h x := by
  rw [Real.fourier_real_eq]; simp

lemma K1_nonneg (x : ℝ) : 0 ≤ powerSpec x := by rw [powerSpec_eq]; positivity

lemma K1_integral_pos : 0 < ∫ x, powerSpec x := by
  have h1 : ((∫ x, powerSpec x : ℝ) : ℂ) = ((∫ u, (window u) ^ 2 : ℝ) : ℂ) := by
    calc ((∫ x, powerSpec x : ℝ) : ℂ) = ∫ x, ((powerSpec x : ℝ) : ℂ) := integral_ofReal.symm
      _ = 𝓕 (fun x => ((powerSpec x : ℝ) : ℂ)) 0 := (fourier_zero_eq _).symm
      _ = φ 0 := by rw [fourier_K1, neg_zero]
      _ = ∫ u, (((window u) ^ 2 : ℝ) : ℂ) := by
          rw [φ, convolution_def]; congr 1; ext u; simp [ψt, ψ, sq]
      _ = _ := integral_ofReal
  have h2 : (∫ x, powerSpec x) = ∫ u, (window u) ^ 2 := by exact_mod_cast h1
  rw [h2]
  have hcont : Continuous (fun u : ℝ => (window u) ^ 2) := (window.continuous).pow 2
  have hcs : HasCompactSupport (fun u : ℝ => (window u) ^ 2) :=
    window.hasCompactSupport.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity)
    (hcont.integrable_of_hasCompactSupport hcs)]
  have : Function.support (fun u : ℝ => (window u) ^ 2) = Metric.ball 0 2 := by
    rw [show (2:ℝ) = window.rOut from rfl, ← window.support_eq]; ext u; simp
  rw [this]; exact Metric.measure_ball_pos _ _ (by norm_num)

lemma fourier_const_mul' (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x => c * f x) t = c * 𝓕 f t := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  congr 1; ext v; simp only [Circle.smul_def, smul_eq_mul]; ring

lemma fourier_integrand_int (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) :
    Integrable (fun v : ℝ => 𝐞 (-(v * t)) • f v) := by
  have := (Real.fourierIntegral_convergent_iff (μ := volume) (f := f) t).2 hf
  simpa [mul_comm] using this

lemma fourier_sub' (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun x => f x - g x) t = 𝓕 f t - 𝓕 g t := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, Real.fourier_real_eq,
    ← integral_sub (fourier_integrand_int f hf t) (fourier_integrand_int g hg t)]
  congr 1; ext v; rw [smul_sub]

lemma fourier_dilate (f : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    𝓕 (fun x => f (a * x)) t = ((a⁻¹ : ℝ) : ℂ) * 𝓕 f (t / a) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have := Measure.integral_comp_mul_left (fun u : ℝ => 𝐞 (-(u * (t / a))) • f u) a
  have e : ∀ x : ℝ, a * x * (t / a) = x * t := fun x => by field_simp
  simp_rw [e] at this
  rw [this, abs_of_pos (inv_pos.mpr ha), Complex.real_smul]

lemma fourier_neg' (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun x => ((f (-x) : ℝ) : ℂ)) t = 𝓕 (fun x => ((f x : ℝ) : ℂ)) (-t) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_neg_eq_self]
  congr 1; ext v
  simp only [neg_neg, mul_neg, neg_mul]

/-! ## The normalised kernel -/

lemma kernel_nonneg (x : ℝ) : 0 ≤ kernel x :=
  mul_nonneg (inv_nonneg.mpr K1_integral_pos.le) (K1_nonneg x)

lemma kernel_int : Integrable kernel := K1_int.const_mul _

lemma kernel_integral : ∫ x, kernel x = 1 := by
  unfold kernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ K1_integral_pos.ne'

lemma kernel_fourier (t : ℝ) (ht : 4 ≤ |t|) : 𝓕 (fun x => ((kernel x : ℝ) : ℂ)) t = 0 := by
  have : (fun x => ((kernel x : ℝ) : ℂ)) =
      fun x => (((∫ y, powerSpec y)⁻¹ : ℝ) : ℂ) * ((powerSpec x : ℝ) : ℂ) := by
    ext x; simp [kernel]
  rw [this, fourier_const_mul', fourier_K1, φ_vanish _ (by rwa [abs_neg]), mul_zero]

/-! ## The dilated kernel -/

section dil

variable {L : ℝ}

lemma kernelL_nonneg (hL : 0 < L) (x : ℝ) : 0 ≤ kernelL L x :=
  mul_nonneg hL.le (kernel_nonneg _)

lemma kernelL_int (hL : 0 < L) : Integrable (kernelL L) :=
  (kernel_int.comp_mul_left' hL.ne').const_mul L

lemma kernelL_integral (hL : 0 < L) : ∫ x, kernelL L x = 1 := by
  unfold kernelL
  rw [integral_const_mul, Measure.integral_comp_mul_left, kernel_integral,
    abs_of_pos (inv_pos.mpr hL), smul_eq_mul, mul_one, mul_inv_cancel₀ hL.ne']

lemma kernelL_fourier (hL : 0 < L) (t : ℝ) (ht : 4 * L ≤ |t|) :
    𝓕 (fun x => ((kernelL L x : ℝ) : ℂ)) t = 0 := by
  have : (fun x => ((kernelL L x : ℝ) : ℂ)) =
      fun x => ((L : ℝ) : ℂ) * ((kernel (L * x) : ℝ) : ℂ) := by
    ext x; simp [kernelL]
  have hd := fourier_dilate (fun y => ((kernel y : ℝ) : ℂ)) L hL t
  rw [this, fourier_const_mul', hd, kernel_fourier, mul_zero, mul_zero]
  rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]; exact ht

lemma innerMass_eq (hL : 0 < L) {δ : ℝ} (hδ : 0 ≤ δ) :
    innerMass δ L = ∫ x in (L * -δ)..(L * δ), kernel x := by
  unfold innerMass kernelL
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun x => kernel x) hL.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

lemma innerMass_nonneg (hL : 0 < L) (δ : ℝ) : 0 ≤ innerMass δ L :=
  setIntegral_nonneg measurableSet_Icc (fun x _ => kernelL_nonneg hL x)

lemma innerMass_le_one (hL : 0 < L) (δ : ℝ) : innerMass δ L ≤ 1 := by
  rw [← kernelL_integral hL]
  exact setIntegral_le_integral (kernelL_int hL)
    (Filter.Eventually.of_forall fun x => kernelL_nonneg hL x)

lemma exists_L (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) : ∃ L : ℝ, 0 < L ∧ 1 - η < innerMass δ L := by
  have ht : Tendsto (fun R : ℝ => ∫ x in (-R)..R, kernel x) atTop (𝓝 1) := by
    rw [← kernel_integral]
    exact intervalIntegral_tendsto_integral kernel_int tendsto_neg_atTop_atBot tendsto_id
  have hev : ∀ᶠ R in atTop, 1 - η < ∫ x in (-R)..R, kernel x :=
    ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨R / δ, div_pos hR hδ, ?_⟩
  rw [innerMass_eq (div_pos hR hδ) hδ.le]
  have e : R / δ * δ = R := by field_simp
  rw [mul_neg, e]
  exact hR₀ R (le_max_left _ _)

end dil

/-! ## The two half-line exponentials -/

lemma gC_meas : Measurable expNegClosed :=
  (Real.measurable_exp.comp measurable_neg).indicator measurableSet_Ici

lemma gO_meas : Measurable expNegOpen :=
  (Real.measurable_exp.comp measurable_neg).indicator measurableSet_Ioi

lemma gC_nonneg (x : ℝ) : 0 ≤ expNegClosed x := by
  unfold expNegClosed; exact Set.indicator_nonneg (fun y _ => (Real.exp_pos _).le) x

lemma gO_nonneg (x : ℝ) : 0 ≤ expNegOpen x := by
  unfold expNegOpen; exact Set.indicator_nonneg (fun y _ => (Real.exp_pos _).le) x

lemma gC_le_exp (x : ℝ) : expNegClosed x ≤ Real.exp (-x) := by
  unfold expNegClosed
  exact Set.indicator_le_self' (fun y _ => (Real.exp_pos _).le) x

lemma gO_le_exp (x : ℝ) : expNegOpen x ≤ Real.exp (-x) := by
  unfold expNegOpen
  exact Set.indicator_le_self' (fun y _ => (Real.exp_pos _).le) x

lemma gC_le_one (x : ℝ) : expNegClosed x ≤ 1 := by
  unfold expNegClosed Set.indicator
  split_ifs with h
  · rw [Real.exp_le_one_iff]; simp at h; linarith
  · norm_num

lemma gO_le_one (x : ℝ) : expNegOpen x ≤ 1 := by
  unfold expNegOpen Set.indicator
  split_ifs with h
  · rw [Real.exp_le_one_iff]; simp at h; linarith
  · norm_num

lemma gO_le_gC (x : ℝ) : expNegOpen x ≤ expNegClosed x := by
  unfold expNegOpen expNegClosed Set.indicator
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_of_lt (show (0:ℝ) < x from h1)) (by simpa using h2)
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma gO_of_nonpos {x : ℝ} (hx : x ≤ 0) : expNegOpen x = 0 := by
  unfold expNegOpen
  exact Set.indicator_of_notMem (by simp; linarith) _

lemma gC_of_nonneg {x : ℝ} (hx : 0 ≤ x) : expNegClosed x = Real.exp (-x) := by
  unfold expNegClosed
  exact Set.indicator_of_mem (by simpa using hx) _

lemma gC_of_neg {x : ℝ} (hx : x < 0) : expNegClosed x = 0 := by
  unfold expNegClosed
  exact Set.indicator_of_notMem (by simpa using hx) _

lemma gO_int : Integrable expNegOpen := by
  unfold expNegOpen
  exact (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0)

lemma gC_int : Integrable expNegClosed := by
  unfold expNegClosed
  exact (integrable_indicator_iff measurableSet_Ici).2
    ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_neg_Ioi 0))

lemma gO_integral : ∫ x, expNegOpen x = 1 := by
  unfold expNegOpen
  rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]

lemma gC_integral : ∫ x, expNegClosed x = 1 := by
  unfold expNegClosed
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_neg_Ioi_zero]

/-! ## Convolutions -/

noncomputable def conv (K h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, K y * h (x - y)

lemma conv_eq (K h : ℝ → ℝ) : conv K h = K ⋆[ContinuousLinearMap.mul ℝ ℝ] h := by
  ext x; rw [convolution_def]; rfl

lemma conv_int {K h : ℝ → ℝ} (hK : Integrable K) (hh : Integrable h) : Integrable (conv K h) := by
  rw [conv_eq]; exact hK.integrable_convolution _ hh

lemma conv_integral {K h : ℝ → ℝ} (hK : Integrable K) (hh : Integrable h) :
    ∫ x, conv K h x = (∫ x, K x) * ∫ x, h x := by
  rw [conv_eq, integral_convolution _ hK hh]; rfl

lemma conv_ofReal (K h : ℝ → ℝ) :
    (fun x => ((conv K h x : ℝ) : ℂ)) =
      (fun x => ((K x : ℝ) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => ((h x : ℝ) : ℂ)) := by
  ext x
  rw [convolution_def, conv, ← integral_complex_ofReal]
  congr 1; ext y; simp

lemma conv_fourier {K h : ℝ → ℝ} (hK : Integrable K) (hh : Integrable h) (t : ℝ) :
    𝓕 (fun x => ((conv K h x : ℝ) : ℂ)) t =
      𝓕 (fun x => ((K x : ℝ) : ℂ)) t * 𝓕 (fun x => ((h x : ℝ) : ℂ)) t := by
  rw [conv_ofReal]
  exact Real.fourier_mul_convolution_eq hK.ofReal hh.ofReal t

lemma conv_le {K h : ℝ → ℝ} (hK : Integrable K) (hK0 : ∀ y, 0 ≤ K y)
    (hhm : Measurable h) (hh1 : ∀ z, h z ≤ 1) (hh0 : ∀ z, 0 ≤ h z) (x : ℝ) :
    conv K h x ≤ ∫ y, K y := by
  unfold conv
  have hm : Integrable (fun y => K y * h (x - y)) := by
    refine hK.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (hhm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _)]; exact hh1 _
  refine integral_mono hm hK fun y => ?_
  simpa using mul_le_mul_of_nonneg_left (hh1 (x - y)) (hK0 y)

lemma conv_nonneg {K h : ℝ → ℝ} (hK0 : ∀ y, 0 ≤ K y) (hh0 : ∀ z, 0 ≤ h z) (x : ℝ) :
    0 ≤ conv K h x :=
  integral_nonneg fun y => mul_nonneg (hK0 y) (hh0 _)

lemma prod_int {K h : ℝ → ℝ} (hK : Integrable K) (hh : Integrable h)
    {c : ℝ} (hb : ∀ z, |h z| ≤ c) (x a : ℝ) :
    Integrable (fun y => K y * h (x - y + a)) := by
  refine hK.mul_bdd (c := c) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have : (fun y => h (x - y + a)) = fun y => h ((x + a) - y) := by
      ext y; rw [show x - y + a = x + a - y by ring]
    rw [this]
    exact (hh.comp_sub_left (x + a)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hb _

/-! ## The majorant -/

section plus

variable {δ L : ℝ}

noncomputable def cc (δ L : ℝ) : ℝ := Real.exp (2 * δ) / innerMass δ L

lemma fPlus_eq (δ L : ℝ) :
    fPlus δ L = fun x => cc δ L * conv (kernelL L) (fun z => expNegClosed (z + δ)) x := rfl

lemma gCshift_int (a : ℝ) : Integrable (fun z => expNegClosed (z + a)) := gC_int.comp_add_right a

lemma fPlus_int (hL : 0 < L) : Integrable (fPlus δ L) := by
  rw [fPlus_eq]; exact (conv_int (kernelL_int hL) (gCshift_int δ)).const_mul _

lemma fPlus_integral (hL : 0 < L) : ∫ x, fPlus δ L x = cc δ L := by
  rw [fPlus_eq, integral_const_mul, conv_integral (kernelL_int hL) (gCshift_int δ),
    kernelL_integral hL, integral_add_right_eq_self, gC_integral, one_mul, mul_one]

lemma fPlus_fourier (hL : 0 < L) (t : ℝ) (ht : 4 * L ≤ |t|) :
    𝓕 (fun x => ((fPlus δ L x : ℝ) : ℂ)) t = 0 := by
  have : (fun x => ((fPlus δ L x : ℝ) : ℂ)) = fun x => ((cc δ L : ℝ) : ℂ) *
      ((conv (kernelL L) (fun z => expNegClosed (z + δ)) x : ℝ) : ℂ) := by
    ext x; rw [fPlus_eq]; push_cast; rfl
  rw [this, fourier_const_mul', conv_fourier (kernelL_int hL) (gCshift_int δ),
    kernelL_fourier hL t ht, zero_mul, mul_zero]

lemma cc_nonneg (hL : 0 < L) : 0 ≤ cc δ L :=
  div_nonneg (Real.exp_pos _).le (innerMass_nonneg hL δ)

lemma fPlus_nonneg (hL : 0 < L) (x : ℝ) : 0 ≤ fPlus δ L x := by
  rw [fPlus_eq]
  exact mul_nonneg (cc_nonneg hL) (conv_nonneg (kernelL_nonneg hL) (fun z => gC_nonneg _) x)

lemma fPlus_le (hL : 0 < L) (x : ℝ) : fPlus δ L x ≤ cc δ L := by
  rw [fPlus_eq]
  have := conv_le (h := fun z => expNegClosed (z + δ)) (kernelL_int hL) (kernelL_nonneg hL)
    (gC_meas.comp (measurable_id.add_const δ)) (fun z => gC_le_one _) (fun z => gC_nonneg _) x
  rw [kernelL_integral hL] at this
  simpa using mul_le_mul_of_nonneg_left this (cc_nonneg hL)

lemma fPlus_shift (z : ℝ) : fPlus δ L (z - δ) = cc δ L * conv (kernelL L) expNegClosed z := by
  rw [fPlus_eq]; simp only [conv]
  congr 1; congr 1; ext y; rw [show z - δ - y + δ = z - y by ring]

lemma fPlus_ge (hL : 0 < L) (hm : 0 < innerMass δ L) (x : ℝ) :
    expNegClosed x ≤ fPlus δ L x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [gC_of_neg hx]; exact fPlus_nonneg hL x
  rw [gC_of_nonneg hx, fPlus_eq]
  simp only [conv]
  have hP : Integrable (fun y => kernelL L y * expNegClosed (x - y + δ)) :=
    prod_int (kernelL_int hL) gC_int
      (fun z => by rw [abs_of_nonneg (gC_nonneg z)]; exact gC_le_one z) x δ
  have h1 : ∫ y in Set.Icc (-δ) δ, kernelL L y * expNegClosed (x - y + δ) ≤
      ∫ y, kernelL L y * expNegClosed (x - y + δ) :=
    setIntegral_le_integral hP (Filter.Eventually.of_forall fun y =>
      mul_nonneg (kernelL_nonneg hL y) (gC_nonneg _))
  have h2 : ∫ y in Set.Icc (-δ) δ, kernelL L y * Real.exp (-x - 2 * δ) ≤
      ∫ y in Set.Icc (-δ) δ, kernelL L y * expNegClosed (x - y + δ) := by
    refine setIntegral_mono_on ((kernelL_int hL).mul_const _).integrableOn hP.integrableOn
      measurableSet_Icc fun y hy => ?_
    refine mul_le_mul_of_nonneg_left ?_ (kernelL_nonneg hL y)
    rw [gC_of_nonneg (by linarith [hy.2])]
    exact Real.exp_le_exp.2 (by linarith [hy.1])
  rw [integral_mul_const] at h2
  have h3 : innerMass δ L * Real.exp (-x - 2 * δ) ≤
      ∫ y, kernelL L y * expNegClosed (x - y + δ) := le_trans h2 h1
  have e : Real.exp (2 * δ) / innerMass δ L * (innerMass δ L * Real.exp (-x - 2 * δ)) =
      Real.exp (-x) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hm.ne', ← Real.exp_add]; ring_nf
  calc Real.exp (-x) = cc δ L * (innerMass δ L * Real.exp (-x - 2 * δ)) := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (cc_nonneg hL)

end plus

/-! ## The minorant -/

section minus

variable {δ L : ℝ}

noncomputable def Ktail (δ L : ℝ) : ℝ → ℝ := (Set.Icc (-δ) δ)ᶜ.indicator (kernelL L)

noncomputable def Fsh (δ L : ℝ) (z : ℝ) : ℝ := fPlus δ L (z - δ)

lemma Fsh_eq (δ L : ℝ) : Fsh δ L = fun z => cc δ L * conv (kernelL L) expNegClosed z := by
  ext z; exact fPlus_shift z

lemma Fsh_int (hL : 0 < L) : Integrable (Fsh δ L) := by
  rw [Fsh_eq]; exact (conv_int (kernelL_int hL) gC_int).const_mul _

lemma Ktail_int (hL : 0 < L) : Integrable (Ktail δ L) :=
  (kernelL_int hL).indicator (measurableSet_Icc.compl)

lemma Ktail_integral (hL : 0 < L) : ∫ x, Ktail δ L x = 1 - innerMass δ L := by
  unfold Ktail innerMass
  rw [integral_indicator measurableSet_Icc.compl, ← kernelL_integral hL,
    ← integral_add_compl measurableSet_Icc (kernelL_int hL)]
  ring

lemma gOshift_int (a : ℝ) : Integrable (fun z => expNegOpen (z + a)) := gO_int.comp_add_right a

lemma fMinus_eq (δ L : ℝ) : fMinus δ L = fun x => Real.exp (-(2 * δ)) *
    (conv (kernelL L) (fun z => expNegOpen (z + -δ)) x - conv (Ktail δ L) (Fsh δ L) x) := by
  ext x
  simp only [fMinus, conv, Ktail, Fsh]
  rw [← integral_indicator measurableSet_Icc.compl]
  have e1 : (∫ y, kernelL L y * expNegOpen (x - y - δ)) =
      ∫ y, kernelL L y * expNegOpen (x - y + -δ) := by
    congr 1
  have e2 : (∫ y, (Set.Icc (-δ) δ)ᶜ.indicator (fun y => kernelL L y * fPlus δ L (x - y - δ)) y) =
      ∫ y, (Set.Icc (-δ) δ)ᶜ.indicator (kernelL L) y * fPlus δ L (x - y - δ) := by
    congr 1; ext y; exact Set.indicator_mul_left _ _ _
  rw [e1, e2]

lemma fMinus_int (hL : 0 < L) : Integrable (fMinus δ L) := by
  rw [fMinus_eq]
  exact ((conv_int (kernelL_int hL) (gOshift_int _)).sub
    (conv_int (Ktail_int hL) (Fsh_int hL))).const_mul _

lemma fMinus_integral (hL : 0 < L) :
    ∫ x, fMinus δ L x = Real.exp (-(2 * δ)) * (1 - (1 - innerMass δ L) * cc δ L) := by
  rw [fMinus_eq, integral_const_mul, integral_sub (conv_int (kernelL_int hL) (gOshift_int _))
    (conv_int (Ktail_int hL) (Fsh_int hL)),
    conv_integral (kernelL_int hL) (gOshift_int _), conv_integral (Ktail_int hL) (Fsh_int hL),
    kernelL_integral hL, integral_add_right_eq_self, gO_integral, Ktail_integral hL]
  congr 2
  · ring
  · congr 1
    unfold Fsh
    rw [integral_sub_right_eq_self, fPlus_integral hL]

lemma fMinus_fourier (hL : 0 < L) (t : ℝ) (ht : 4 * L ≤ |t|) :
    𝓕 (fun x => ((fMinus δ L x : ℝ) : ℂ)) t = 0 := by
  have : (fun x => ((fMinus δ L x : ℝ) : ℂ)) = fun x => ((Real.exp (-(2 * δ)) : ℝ) : ℂ) *
      (((conv (kernelL L) (fun z => expNegOpen (z + -δ)) x : ℝ) : ℂ) -
        ((conv (Ktail δ L) (Fsh δ L) x : ℝ) : ℂ)) := by
    ext x; rw [fMinus_eq]; push_cast; rfl
  have hF : 𝓕 (fun x => ((Fsh δ L x : ℝ) : ℂ)) t = 0 := by
    have : (fun x => ((Fsh δ L x : ℝ) : ℂ)) = fun x => ((cc δ L : ℝ) : ℂ) *
        ((conv (kernelL L) expNegClosed x : ℝ) : ℂ) := by
      ext x; rw [Fsh_eq]; push_cast; rfl
    rw [this, fourier_const_mul', conv_fourier (kernelL_int hL) gC_int, kernelL_fourier hL t ht,
      zero_mul, mul_zero]
  rw [this, fourier_const_mul',
    fourier_sub' (fun x => ((conv (kernelL L) (fun z => expNegOpen (z + -δ)) x : ℝ) : ℂ))
      (fun x => ((conv (Ktail δ L) (Fsh δ L) x : ℝ) : ℂ))
      (conv_int (kernelL_int hL) (gOshift_int _)).ofReal
      (conv_int (Ktail_int hL) (Fsh_int hL)).ofReal,
    conv_fourier (kernelL_int hL) (gOshift_int _), conv_fourier (Ktail_int hL) (Fsh_int hL),
    kernelL_fourier hL t ht, hF]
  simp

lemma fMinus_le (hL : 0 < L) (hm : 0 < innerMass δ L) (x : ℝ) :
    fMinus δ L x ≤ expNegOpen x := by
  have hP : Integrable (fun y => kernelL L y * expNegOpen (x - y + -δ)) :=
    prod_int (kernelL_int hL) gO_int
      (fun z => by rw [abs_of_nonneg (gO_nonneg z)]; exact gO_le_one z) x (-δ)
  have hQ : Integrable (fun y => kernelL L y * fPlus δ L (x - y + -δ)) :=
    prod_int (kernelL_int hL) (fPlus_int hL)
      (fun z => by rw [abs_of_nonneg (fPlus_nonneg hL z)]; exact fPlus_le hL z) x (-δ)
  have hsplit := integral_add_compl (μ := volume) (s := Set.Icc (-δ) δ) measurableSet_Icc hP
  have htail : ∫ y in (Set.Icc (-δ) δ)ᶜ, kernelL L y * expNegOpen (x - y + -δ) ≤
      ∫ y in (Set.Icc (-δ) δ)ᶜ, kernelL L y * fPlus δ L (x - y + -δ) :=
    setIntegral_mono hP.integrableOn hQ.integrableOn fun y =>
      mul_le_mul_of_nonneg_left (le_trans (gO_le_gC _) (fPlus_ge hL hm _)) (kernelL_nonneg hL y)
  have hcorr : conv (Ktail δ L) (Fsh δ L) x =
      ∫ y in (Set.Icc (-δ) δ)ᶜ, kernelL L y * fPlus δ L (x - y + -δ) := by
    simp only [conv, Ktail, Fsh]
    rw [← integral_indicator measurableSet_Icc.compl]
    congr 1; ext y
    rw [Set.indicator_mul_left, ← sub_eq_add_neg]
  have hA : conv (kernelL L) (fun z => expNegOpen (z + -δ)) x =
      ∫ y, kernelL L y * expNegOpen (x - y + -δ) := rfl
  have hfm : fMinus δ L x = Real.exp (-(2 * δ)) *
      (conv (kernelL L) (fun z => expNegOpen (z + -δ)) x - conv (Ktail δ L) (Fsh δ L) x) := by
    rw [fMinus_eq]
  have hkey : fMinus δ L x ≤ Real.exp (-(2 * δ)) *
      ∫ y in Set.Icc (-δ) δ, kernelL L y * expNegOpen (x - y + -δ) := by
    rw [hfm, hA, hcorr, ← hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  rcases le_or_gt x 0 with hx | hx
  · have h0 : ∫ y in Set.Icc (-δ) δ, kernelL L y * expNegOpen (x - y + -δ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [gO_of_nonpos (by linarith [hy.1]), mul_zero]
    rw [h0, mul_zero] at hkey
    rw [gO_of_nonpos hx]; exact hkey
  · have hgx : expNegOpen x = Real.exp (-x) := by
      unfold expNegOpen; exact Set.indicator_of_mem (by simpa using hx) _
    have h1 : ∫ y in Set.Icc (-δ) δ, kernelL L y * expNegOpen (x - y + -δ) ≤
        ∫ y in Set.Icc (-δ) δ, kernelL L y * Real.exp (-x + 2 * δ) := by
      refine setIntegral_mono_on hP.integrableOn ((kernelL_int hL).mul_const _).integrableOn
        measurableSet_Icc fun y hy => ?_
      refine mul_le_mul_of_nonneg_left ?_ (kernelL_nonneg hL y)
      refine le_trans (gO_le_exp _) (Real.exp_le_exp.2 ?_)
      linarith [hy.2]
    rw [integral_mul_const] at h1
    have h2 : innerMass δ L * Real.exp (-x + 2 * δ) ≤ Real.exp (-x + 2 * δ) := by
      have := innerMass_le_one hL δ
      have := Real.exp_pos (-x + 2 * δ)
      nlinarith
    have h3 : Real.exp (-(2 * δ)) * Real.exp (-x + 2 * δ) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    rw [hgx]
    calc fMinus δ L x ≤ Real.exp (-(2 * δ)) * (innerMass δ L * Real.exp (-x + 2 * δ)) := by
          unfold innerMass at h2 ⊢; exact le_trans hkey
            (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ ≤ Real.exp (-(2 * δ)) * Real.exp (-x + 2 * δ) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-x) := h3

end minus

/-! ## Assembly -/

lemma mirO (x : ℝ) : expOpenNeg x = expNegOpen (-x) := by
  unfold expOpenNeg expNegOpen
  by_cases h : x < 0
  · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (by simpa using h), neg_neg]
  · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (by simpa using h)]

lemma mirC (x : ℝ) : expClosedNeg x = expNegClosed (-x) := by
  unfold expClosedNeg expNegClosed
  by_cases h : x ≤ 0
  · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (by simpa using h), neg_neg]
  · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (by simpa using h)]

lemma sandwich_neg {lo up lo' up' : ℝ → ℝ} {ε T : ℝ} {fm fp : ℝ → ℝ}
    (h : IsBandLimitedSandwich lo up ε T fm fp) (hlo : ∀ x, lo' x = lo (-x))
    (hup : ∀ x, up' x = up (-x)) :
    IsBandLimitedSandwich lo' up' ε T (fun x => fm (-x)) (fun x => fp (-x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1.comp_neg, h2.comp_neg, fun t ht => ?_, fun t ht => ?_, fun x => ?_, fun x => ?_,
    ?_, ?_, ?_⟩
  · rw [fourier_neg']; exact h3 (-t) (by rwa [abs_neg])
  · rw [fourier_neg']; exact h4 (-t) (by rwa [abs_neg])
  · rw [hlo]; exact h5 (-x)
  · rw [hup]; exact h6 (-x)
  · rw [integral_neg_eq_self fm volume]; exact h7
  · rw [integral_neg_eq_self fm volume, integral_neg_eq_self fp volume]; exact h8
  · rw [integral_neg_eq_self fp volume]; exact h9

lemma numerics {ε η m : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hηε : η ≤ ε / 8)
    (hm1 : m ≤ 1) (hm : 1 - η < m) :
    1 - ε < Real.exp (-(2 * η)) * (1 - (1 - m) * (Real.exp (2 * η) / m)) ∧
    Real.exp (-(2 * η)) * (1 - (1 - m) * (Real.exp (2 * η) / m)) < Real.exp (2 * η) / m ∧
    Real.exp (2 * η) / m < 1 + ε := by
  have hm0 : 0 < m := by linarith
  set E := Real.exp (2 * η) with hE
  set e := Real.exp (-(2 * η)) with he
  have hEe : E * e = 1 := by rw [hE, he, ← Real.exp_add]; simp
  have he1 : 1 - 2 * η ≤ e := by
    have := Real.add_one_le_exp (-(2 * η)); rw [he]; linarith
  have hE1 : 1 < E := by
    have := Real.add_one_le_exp (2 * η); rw [hE]; linarith
  have he_lt : e < 1 := by
    rw [he, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hkey : e * (1 - (1 - m) * (E / m)) = e - (1 - m) / m := by
    have : e * ((1 - m) * (E / m)) = (1 - m) / m := by
      rw [show e * ((1 - m) * (E / m)) = (1 - m) * (E * e) / m by ring, hEe, mul_one]
    rw [mul_sub, mul_one, this]
  rw [hkey]
  have hq0 : 0 ≤ (1 - m) / m := div_nonneg (by linarith) hm0.le
  refine ⟨?_, ?_, ?_⟩
  · have hq : (1 - m) / m ≤ 2 * η := by
      rw [div_le_iff₀ hm0]; nlinarith
    linarith
  · have : E ≤ E / m := by
      rw [le_div_iff₀ hm0]; nlinarith
    linarith
  · rw [div_lt_iff₀ hm0]
    have h1 : E * (1 - 2 * η) ≤ 1 := by
      calc E * (1 - 2 * η) ≤ E * e := mul_le_mul_of_nonneg_left he1 (by linarith)
        _ = 1 := hEe
    have h2 : 1 < (1 + ε) * (1 - η) * (1 - 2 * η) := by
      have h2a : 1 - 3 * η ≤ (1 - η) * (1 - 2 * η) := by nlinarith [sq_nonneg η]
      have h2b : 1 < (1 + ε) * (1 - 3 * η) := by
        nlinarith [mul_nonneg hε.le (sub_nonneg.2 hη1)]
      have := mul_le_mul_of_nonneg_left h2a (show (0:ℝ) ≤ 1 + ε by linarith)
      rw [mul_assoc]; linarith
    have h3 : E < (1 + ε) * (1 - η) := by
      have h12 : 0 < 1 - 2 * η := by linarith
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.mp hc) h12.le
      linarith
    nlinarith

/-- The explicit construction works with `T = 4 L`, for `e^{-x} 1_{x ≥ 0}` and its mirror image. -/
theorem construction (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, 0 < L ∧
    IsBandLimitedSandwich expNegOpen expNegClosed ε (4 * L) (fMinus δ L) (fPlus δ L) ∧
    IsBandLimitedSandwich expOpenNeg expClosedNeg ε (4 * L)
      (fun x => fMinus δ L (-x)) (fun x => fPlus δ L (-x)) := by
  set η := min ε 1 / 8 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 8 := by
    have := min_le_right ε 1; rw [hηdef]; linarith
  have hηε : η ≤ ε / 8 := by
    have := min_le_left ε 1; rw [hηdef]; linarith
  obtain ⟨L, hL, hmL⟩ := exists_L η η hη hη
  have hm1 := innerMass_le_one hL η
  have hm0 : 0 < innerMass η L := by linarith
  obtain ⟨n1, n2, n3⟩ := numerics hε hη hη1 hηε hm1 hmL
  have hS : IsBandLimitedSandwich expNegOpen expNegClosed ε (4 * L) (fMinus η L) (fPlus η L) := by
    refine ⟨fMinus_int hL, fPlus_int hL, fun t ht => fMinus_fourier hL t ht,
      fun t ht => fPlus_fourier hL t ht, fun x => fMinus_le hL hm0 x, fun x => fPlus_ge hL hm0 x,
      ?_, ?_, ?_⟩
    · rw [fMinus_integral hL]; exact n1
    · rw [fMinus_integral hL, fPlus_integral hL]; exact n2
    · rw [fPlus_integral hL]; exact n3
  exact ⟨η, hη, L, hL, hS, sandwich_neg hS mirO mirC⟩

end OMA.P_mo_245739

theorem OMA.solution : type_of% @OMA.S_mo_245739.main := by
  intro ε hε
  obtain ⟨δ, -, L, -, h1, h2⟩ := OMA.P_mo_245739.construction ε hε
  exact ⟨⟨4 * L, _, _, h1⟩, ⟨4 * L, _, _, h2⟩⟩

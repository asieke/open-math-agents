import OMAStatements.S_mo_414365

open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology ComplexConjugate
open OMA.S_mo_414365

namespace ZetaStrip

-- Subtract the linear term from the counting function on the positive tail.
noncomputable def remF : ℝ → ℂ := (Ioi (1 : ℝ)).indicator
  (fun x ↦ ((⌊x⌋₊ : ℝ) + 1 - x : ℝ))

lemma rem_meas : Measurable remF := by
  unfold remF
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

lemma rem_le (x : ℝ) : ‖remF x‖ ≤ 1 := by
  by_cases h : 1 < x
  · simp only [remF, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from h), norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [Nat.lt_floor_add_one x])]
    linarith [Nat.floor_le (by linarith : 0 ≤ x)]
  · simp [remF, h]

lemma rem_local : LocallyIntegrableOn remF (Ioi 0) :=
  (locallyIntegrableOn_const (μ := volume) (s := Ioi (0 : ℝ)) (1 : ℝ)).mono
    rem_meas.aestronglyMeasurable (.of_forall fun x ↦ by simpa using rem_le x)

lemma rem_top : remF =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
  apply isBigO_of_le atTop
  intro x
  simpa using rem_le x

lemma rem_bot (b : ℝ) : remF =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  simp [remF, not_lt.mpr ht.le]

lemma rem_conv (s : ℂ) (hs : s.re < 0) : MellinConvergent remF s :=
  mellinConvergent_of_isBigO_rpow rem_local rem_top hs (rem_bot (s.re - 1)) (by linarith)

lemma rem_diff (s : ℂ) (hs : s.re < 0) : DifferentiableAt ℂ (mellin remF) s :=
  mellin_differentiableAt_of_isBigO_rpow rem_local rem_top hs (rem_bot (s.re - 1)) (by linarith)

lemma rem_eq (s : ℂ) : mellin remF (-s) =
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℂ) + 1 - t) := by
  unfold mellin remF
  simp_rw [← indicator_smul, setIntegral_indicator measurableSet_Ioi]
  simp [smul_eq_mul]

-- Partial summation identifies the transform in the half-plane of absolute convergence.
lemma rem_zeta_right (s : ℂ) (hs : 1 < s.re) :
    riemannZeta₀ s = s * mellin remF (-s) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hs1 : s ≠ 1 := fun e ↦ by simp [e] at hs
  have hr : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring]
    rw [div_neg, neg_div, neg_neg]
  have hr' : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, ofReal_one, one_cpow]
    ring
  have hsum := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (r := 1) zero_le_one hs
    (by simpa using (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop))
  rw [LSeries_one_eq_riemannZeta hs] at hsum
  simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, neg_add_rev] at hsum
  have hM := rem_conv (-s) (by simp; linarith)
  have hMi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℂ) + 1 - t)) (Ioi 1) := by
    refine (hM.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [remF, ht, smul_eq_mul]
  have heq : (∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-1 + -s)) =
      mellin remF (-s) + 1 / (s - 1) - 1 / s := by
    rw [rem_eq, ← hr, ← hr', ← integral_add hMi (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one),
      ← integral_sub (hMi.fun_add (integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) zero_lt_one))
        (integrableOn_Ioi_cpow_of_lt (a := -s - 1) (by simp; linarith) zero_lt_one)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by have := mem_Ioi.mp ht; linarith)
    dsimp only
    rw [show -1 + -s = -s - 1 by ring,
        show (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * (t : ℂ) by
          conv_lhs => rw [show -s = (-s - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]]
    ring
  rw [heq] at hsum
  rw [riemannZeta₀, if_neg hs1, hsum]
  field_simp
  ring

lemma rem_zeta (s : ℂ) (hs : 0 < s.re) :
    riemannZeta₀ s = s * mellin remF (-s) := by
  let U := {z : ℂ | 0 < z.re}
  have hO : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z ↦ z * mellin remF (-z)) U := by
    intro z hz
    exact (differentiableAt_id.mul ((rem_diff (-z) (by simpa [U] using hz)).comp z
      differentiableAt_id.neg)).differentiableWithinAt
  exact (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd hO) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num [U] : (2 : ℂ) ∈ U)
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re)) rem_zeta_right) hs

@[simp] lemma vp_re (t : ℝ) : (verticalPoint t).re = 1 / 2 := by
  simp [verticalPoint]

@[simp] lemma vp_im (t : ℝ) : (verticalPoint t).im = t := by
  simp [verticalPoint]

lemma vp_ne_one (t : ℝ) : verticalPoint t ≠ 1 := fun e ↦ by
  have := congrArg Complex.re e
  norm_num at this

lemma vp_conj (t : ℝ) : conj (verticalPoint t) = verticalPoint (-t) := by
  apply Complex.ext <;> simp

lemma vp_cont : Continuous verticalPoint := by unfold verticalPoint; fun_prop

lemma zeta_cont : Continuous (fun t ↦ riemannZeta (verticalPoint t)) := by
  exact continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_riemannZeta (vp_ne_one t)).continuousAt.comp vp_cont.continuousAt

lemma vi_cont (k : ℕ) (s L : ℂ) : Continuous (verticalIntegrand k s L) := by
  have hg : Continuous (fun t ↦ Complex.Gamma (verticalPoint t)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp vp_cont.continuousAt
    intro n hn
    have h := congrArg Complex.re hn
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz := zeta_cont
  have hv := vp_cont
  unfold verticalIntegrand
  fun_prop (disch := assumption)

lemma gamma_sq (t : ℝ) : ‖Complex.Gamma (verticalPoint t)‖ ^ 2 =
    π / Real.cosh (π * |t|) := by
  have hc : 1 - verticalPoint t = conj (verticalPoint t) := by
    apply Complex.ext <;> simp
    ring
  have hsin : Complex.sin (π * verticalPoint t) = Real.cosh (π * t) := by
    rw [show (π : ℂ) * verticalPoint t = π / 2 + ((π * t : ℝ) : ℂ) * I by
      unfold verticalPoint; push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
    ring
  have h := congrArg Complex.re (Complex.Gamma_mul_Gamma_one_sub (verticalPoint t))
  rw [hc, Complex.Gamma_conj, Complex.mul_conj, hsin, ← Complex.ofReal_div] at h
  rw [Complex.sq_norm]
  rw [show π * |t| = |π * t| by rw [abs_mul, abs_of_pos Real.pi_pos], Real.cosh_abs]
  exact h

noncomputable def amp (t : ℝ) := ‖Complex.Gamma (verticalPoint t)‖ * Real.exp (π * |t| / 2)

lemma amp_bounds (t : ℝ) : 1 ≤ amp t ∧ amp t ≤ 4 := by
  let u := π * |t|
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h1 : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]
  have h2 : Real.exp u ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have he : amp t ^ 2 * Real.cosh u = π * Real.exp u := by
    rw [amp, mul_pow, gamma_sq, sq (Real.exp _), ← Real.exp_add]
    change π / Real.cosh u * Real.exp (u / 2 + u / 2) * Real.cosh u = _
    rw [add_halves]
    field_simp [(Real.cosh_pos u).ne']
  have hc := Real.cosh_pos u
  have ha : 0 ≤ amp t := by unfold amp; positivity
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  constructor
  · by_contra! h
    have := mul_lt_mul_of_pos_right (show amp t ^ 2 < 1 by nlinarith) hc
    nlinarith [Real.exp_pos u, mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith) (Real.exp_pos u).le]
  · by_contra! h
    have := mul_lt_mul_of_pos_right (show 16 < amp t ^ 2 by nlinarith) hc
    nlinarith [mul_le_mul_of_nonneg_right hπ'.le (Real.exp_pos u).le]

noncomputable def scale (s L : ℂ) := Real.exp ((I * s / 2).re - L.re / 2)

lemma vi_norm (k : ℕ) (s L : ℂ) (t : ℝ) :
    ‖verticalIntegrand k s L t‖ = scale s L * amp t ^ k *
      ‖riemannZeta (verticalPoint t)‖ ^ (2 * k) *
      Real.exp (t * L.im - (k : ℝ) * π / 2 * |t|) := by
  simp only [verticalIntegrand, norm_mul, norm_pow, Complex.norm_exp, scale, amp, mul_pow,
    ← Real.exp_nat_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, vp_re, vp_im]
  set G := ‖Complex.Gamma (verticalPoint t)‖ ^ k
  set Z := ‖riemannZeta (verticalPoint t)‖ ^ (2 * k)
  calc
    _ = G * Z * Real.exp ((I * s / 2).re + (-(1 / 2) * L.re - -t * L.im)) := by rw [Real.exp_add]; ring
    _ = _ := by
      rw [show (I * s / 2).re + (-(1 / 2) * L.re - -t * L.im) =
        ((I * s / 2).re - L.re / 2) + (k : ℝ) * (π * |t| / 2) +
          (t * L.im - (k : ℝ) * π / 2 * |t|) by ring, Real.exp_add, Real.exp_add]
      ring

open scoped FourierTransform

lemma rem_left {x : ℝ} (hx : x < 1) : remF x = 0 := by
  simp [remF, not_lt.mpr hx.le]

lemma rem_right {x : ℝ} (hx : 1 < x) (hx' : x < 2) : remF x = (2 : ℂ) - x := by
  have h : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; exact ⟨hx.le, hx'⟩)
  simp [remF, hx, h]
  ring

-- The inverse transform would be continuous at the jump from zero to one.
lemma rem_jump : ¬ VerticalIntegrable (mellin remF) (-(1 / 2)) := by
  intro h
  let σ : ℝ := -(1 / 2)
  let F := mellinInv σ (mellin remF)
  let g := fun y : ℝ ↦ mellin remF ((σ : ℂ) + (2 * π * y : ℝ) * I)
  have hg : Integrable g := by
    convert h.comp_mul_right' (show 2 * π ≠ 0 by positivity) using 1
    funext x
    dsimp [g, σ]
    push_cast
    ring_nf
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hF : ContinuousAt F 1 := by
    have hc' : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (-(σ : ℂ)) • 𝓕 g (Real.log x)) 1 :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (.inr one_ne_zero)).smul
        (hc.continuousAt.comp (Real.continuousAt_log one_ne_zero))
    apply hc'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [show F x = _ from mellinInv_eq_fourierInv σ _ hx, Real.fourierInv_eq_fourier_neg, neg_neg]
    simp [g]
  have hi (x : ℝ) (hx : 0 < x) (hc : ContinuousAt remF x) : F x = remF x :=
    mellinInv_mellin_eq σ remF hx (rem_conv _ (by norm_num [σ])) h hc
  have hleft (x : ℝ) (hx : 0 < x) (hx' : x < 1) : F x = 0 := by
    rw [hi x hx, rem_left hx']
    exact continuousAt_const.congr_of_eventuallyEq ((gt_mem_nhds hx').mono fun y hy ↦ rem_left hy)
  have hright (x : ℝ) (hx : 1 < x) (hx' : x < 2) : F x = (2 : ℂ) - x := by
    rw [hi x (by linarith), rem_right hx hx']
    apply (show ContinuousAt (fun y : ℝ ↦ (2 : ℂ) - y) x by fun_prop).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx, gt_mem_nhds hx'] with y hy hy'
    exact rem_right hy hy'
  have hl : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy hy'
    exact (hleft y hy' hy).symm
  have hr : Tendsto F (𝓝[>] 1) (𝓝 (2 - (1 : ℂ))) := by
    have ht : ContinuousAt (fun x : ℝ ↦ (2 : ℂ) - x) 1 := by fun_prop
    apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with y hy hy'
    exact (hright y hy hy').symm
  have h0 := tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds) hl
  have h1 := tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds) hr
  norm_num [h0] at h1

lemma vp_inv_bound {z : ℂ} (hz : |z.re| = 1 / 2) :
    ‖z‖⁻¹ ≤ 3 * (1 + |z.im|)⁻¹ := by
  have h₁ := abs_re_le_norm z
  rw [hz] at h₁
  have h₂ := abs_im_le_norm z
  have hn : 0 < ‖z‖ := by linarith
  have ht : 0 < 1 + |z.im| := by positivity
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hn ht]
  linarith

lemma rem_identity (t : ℝ) :
    riemannZeta (verticalPoint t) = (verticalPoint t - 1)⁻¹ +
      verticalPoint t * mellin remF (-verticalPoint t) := by
  rw [riemannZeta_eq_inv_sub_add (vp_ne_one t), rem_zeta _ (by norm_num)]

lemma rem_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖mellin remF (-verticalPoint t)‖ ≤ C := by
  let C := ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ) - 1) * ‖remF x‖
  have hb (t : ℝ) : ‖mellin remF (-verticalPoint t)‖ ≤ C := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  exact ⟨C, (norm_nonneg _).trans (hb 0), hb⟩

lemma zeta_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖riemannZeta (verticalPoint t)‖ ≤ C * (1 + |t|) := by
  obtain ⟨C, hC, hb⟩ := rem_bound
  refine ⟨3 + C, by linarith, fun t ↦ ?_⟩
  have hr := vp_inv_bound (z := verticalPoint t - 1) (by norm_num [abs_of_neg])
  simp only [sub_im, one_im, sub_zero, vp_im] at hr
  have hti : (1 + |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  have hn : ‖verticalPoint t‖ ≤ 1 + |t| := by
    unfold verticalPoint
    apply (norm_add_le _ _).trans
    norm_num
  rw [rem_identity]
  apply (norm_add_le _ _).trans
  rw [norm_inv, norm_mul]
  have hu := mul_le_mul hn (hb t) (norm_nonneg _) (by positivity)
  nlinarith [abs_nonneg t]

-- Young’s inequality makes the Mellin transform integrable under a finite moment hypothesis.
lemma rem_of_moment (n : ℕ) (hn : 1 < n)
    (H : Integrable (fun t ↦ ‖riemannZeta (verticalPoint t)‖ ^ n)) :
    VerticalIntegrable (mellin remF) (-(1 / 2)) := by
  let p : ℝ := n
  let q := Real.conjExponent p
  have hp : 1 < p := by dsimp [p]; exact_mod_cast hn
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hj {r : ℝ} (hr : 1 < r) : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-r)) := by
    exact integrable_one_add_norm (E := ℝ) (μ := volume) (by simpa using hr)
  have hq := hj hpq.symm.lt
  have h2 := hj (show (1 : ℝ) < 2 by norm_num)
  have hm : Integrable (fun t ↦ mellin remF (-verticalPoint t)) := by
    apply ((H.div_const p |>.add (hq.div_const q)).const_mul 3 |>.add (h2.const_mul 9)).mono'
    · apply Continuous.aestronglyMeasurable
      exact continuous_iff_continuousAt.mpr fun t ↦
        (rem_diff _ (by simp)).continuousAt.comp vp_cont.neg.continuousAt
    · apply ae_of_all
      intro t
      let z := verticalPoint t
      let w := (1 + |t|)⁻¹
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hz0 : z ≠ 0 := ne_zero_of_re_pos (by norm_num [z])
      have hz1 : ‖z‖⁻¹ ≤ 3 * w := by simpa [z, w] using
        (vp_inv_bound (z := z) (by norm_num [z]))
      have hz2 : ‖z - 1‖⁻¹ ≤ 3 * w := by simpa [z, w] using
        (vp_inv_bound (z := z - 1) (by norm_num [z]))
      have he : mellin remF (-z) = (riemannZeta z - (z - 1)⁻¹) / z := by
        apply (eq_div_iff hz0).mpr
        linear_combination -(rem_identity t)
      have hY := Real.young_inequality_of_nonneg (norm_nonneg (riemannZeta z)) hw hpq
      rw [show ‖riemannZeta z‖ ^ p = ‖riemannZeta z‖ ^ n by simp [p],
        show w ^ q = (1 + |t|) ^ (-q) by rw [Real.rpow_neg (by positivity)]; exact Real.inv_rpow (by positivity) _] at hY
      rw [he, norm_div, div_eq_mul_inv]
      apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
      rw [norm_inv]
      have hprod := mul_le_mul hz2 hz1 (by positivity) (by positivity)
      have hzprod := mul_le_mul_of_nonneg_left hz1 (norm_nonneg (riemannZeta z))
      change _ ≤ 3 * (‖riemannZeta z‖ ^ n / p + (1 + |t|) ^ (-q) / q) + 9 * (1 + |t|) ^ (-(2 : ℝ))
      rw [Real.rpow_neg (x := 1 + |t|) (by positivity) (2 : ℝ), Real.rpow_two, ← inv_pow]
      change _ ≤ _ + 9 * w ^ 2
      nlinarith
  unfold VerticalIntegrable
  apply hm.comp_neg.congr
  apply ae_of_all
  intro x
  dsimp only
  congr 1
  unfold verticalPoint
  push_cast
  ring

lemma exp_moment (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ n * Real.exp (-d * |t|)) := by
  have h (m : ℕ) : IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-d * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ))
      (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) m]) zero_lt_one hd
  let f := fun t : ℝ ↦ (1 + |t|) ^ n * Real.exp (-d * |t|)
  have hpos : IntegrableOn f (Ioi 0) := by
    apply (((h 0).add (h n)).const_mul ((2 : ℝ) ^ n)).mono'
    · exact (by dsimp [f]; fun_prop : Continuous f).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' := mem_Ioi.mp ht
      simp only [f, abs_of_pos ht', Real.norm_eq_abs, pow_zero, one_mul, Pi.add_apply]
      rw [abs_of_nonneg (by positivity)]
      change _ ≤ 2 ^ n * (Real.exp (-d * t) + t ^ n * Real.exp (-d * t))
      by_cases h1 : t ≤ 1
      · have hb := pow_le_pow_left₀ (show 0 ≤ 1 + t by positivity) (show 1 + t ≤ 2 by linarith) n
        nlinarith [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-d*t)).le,
          mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity)
            (show 0 ≤ t ^ n * Real.exp (-d*t) by positivity)]
      · have hb := pow_le_pow_left₀ (show 0 ≤ 1 + t by positivity) (show 1 + t ≤ 2 * t by linarith) n
        rw [mul_pow] at hb
        nlinarith [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-d*t)).le,
          mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) (Real.exp_pos (-d*t)).le]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  simpa only [f, abs_neg, neg_Ioi, neg_zero] using hpos.comp_neg

lemma strip_inside (k : ℕ) (s L : ℂ) (hL : |L.im| < (k : ℝ) * π / 2) :
    Integrable (verticalIntegrand k s L) := by
  let d := (k : ℝ) * π / 2 - |L.im|
  let n := 2 * k
  obtain ⟨C, hC, hζ⟩ := zeta_bound
  have h := (exp_moment n (show 0 < d from sub_pos.mpr hL)).const_mul
    (scale s L * 4 ^ k * C ^ n)
  apply h.mono' (vi_cont _ _ _).aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [vi_norm]
  have ht : t * L.im ≤ |t| * |L.im| := abs_mul t L.im ▸ le_abs_self _
  have he : t * L.im - k * π / 2 * |t| ≤ -d * |t| := by dsimp [d]; linarith
  have ha : 0 ≤ amp t := (zero_le_one.trans (amp_bounds t).1)
  have hs : 0 ≤ scale s L := (Real.exp_pos _).le
  calc
    _ ≤ scale s L * 4 ^ k * (C * (1 + |t|)) ^ n * Real.exp (-d * |t|) := by
      dsimp [n]
      gcongr
      · exact (amp_bounds t).2
      · exact hζ t
    _ = _ := by rw [mul_pow]; ring

-- At or beyond an endpoint, one of the two reflected integrands dominates the moment.
lemma strip_outside (k : ℕ) (s L : ℂ) (hk : 0 < k) (H : Integrable (verticalIntegrand k s L)) :
    |L.im| < (k : ℝ) * π / 2 := by
  by_contra! h
  apply rem_jump
  apply rem_of_moment (2 * k) (by omega)
  have hs : 0 < scale s L := Real.exp_pos _
  apply (((H.norm).add H.norm.comp_neg).div_const (scale s L)).mono'
    ((zeta_cont.norm.pow _).aestronglyMeasurable)
  apply ae_of_all
  intro t
  have Ht (u : ℝ) (hu : 0 ≤ u * L.im - k * π / 2 * |u|) :
      scale s L * ‖riemannZeta (verticalPoint u)‖ ^ (2 * k) ≤ ‖verticalIntegrand k s L u‖ := by
    rw [vi_norm]
    have ha : 1 ≤ amp u ^ k := one_le_pow₀ (amp_bounds u).1
    have he := Real.one_le_exp hu
    calc
      _ = scale s L * 1 * ‖riemannZeta (verticalPoint u)‖ ^ (2 * k) * 1 := by ring
      _ ≤ _ := by gcongr
  have hζ : ‖riemannZeta (verticalPoint (-t))‖ = ‖riemannZeta (verticalPoint t)‖ := by
    rw [← vp_conj, riemannZeta_conj, norm_conj]
  simp only [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  change _ ≤ (‖verticalIntegrand k s L t‖ + ‖verticalIntegrand k s L (-t)‖) / scale s L
  rw [le_div_iff₀ hs, mul_comm _ (scale s L)]
  have hx := mul_le_mul_of_nonneg_right h (abs_nonneg t)
  have hb : (k : ℝ) * π / 2 * |t| ≤ |t * L.im| := by rwa [abs_mul, mul_comm |t|]
  rcases le_or_gt 0 (t * L.im) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hb
    linarith [Ht t (sub_nonneg.mpr hb), norm_nonneg (verticalIntegrand k s L (-t))]
  · rw [abs_of_neg hneg] at hb
    have h' := Ht (-t) (by rw [abs_neg, neg_mul]; linarith)
    rw [hζ] at h'
    linarith [norm_nonneg (verticalIntegrand k s L t)]

end ZetaStrip

theorem OMA.solution : type_of% @OMA.S_mo_414365.main := by
  intro k s L hk _
  exact ⟨ZetaStrip.strip_outside k s L hk, ZetaStrip.strip_inside k s L⟩

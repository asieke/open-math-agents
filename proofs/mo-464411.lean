import OMAStatements.S_mo_464411
import Mathlib

namespace MO464411

open Filter MeasureTheory Set OMA.S_mo_464411
open scoped Topology ENNReal

lemma ii_sub {E : Type*} [NormedAddCommGroup E] {a b p q : ℝ} {h : ℝ → E}
    (hi : IntegrableOn h (Icc a b))
    (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) : IntervalIntegrable h volume p q :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 (hi.mono_set (Icc_subset_Icc hp hq))

lemma integral_le_whole {a b x : ℝ} {h : ℝ → ℝ} (hi : IntegrableOn h (Icc a b))
    (h0 : ∀ t, 0 ≤ h t) (hx : x ∈ Icc a b) :
    ∫ t in a..x, h t ≤ ∫ t in a..b, h t :=
  intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Eventually.of_forall (fun t => h0 t))
    (ii_sub hi le_rfl (hx.1.trans hx.2) le_rfl)

/-- coefficient bound -/
noncomputable def Gf (U : ℝ → ℂ) (lam : ℂ) (t : ℝ) : ℝ := 1 + ‖lam‖ + ‖U t‖ + ‖U t‖ ^ 2

/-- coefficient difference -/
noncomputable def Df (U U' : ℝ → ℂ) (lam lam' : ℂ) (t : ℝ) : ℝ :=
  ‖lam - lam'‖ + ‖U t - U' t‖ + ‖U t ^ 2 - U' t ^ 2‖

lemma Gf_nonneg (U : ℝ → ℂ) (lam : ℂ) (t : ℝ) : 0 ≤ Gf U lam t := by
  unfold Gf; positivity

lemma Df_nonneg (U U' : ℝ → ℂ) (lam lam' : ℂ) (t : ℝ) : 0 ≤ Df U U' lam lam' t := by
  unfold Df; positivity

lemma Gf_le (U U' : ℝ → ℂ) (lam lam' : ℂ) (t : ℝ) :
    Gf U lam t ≤ Gf U' lam' t + Df U U' lam lam' t := by
  unfold Gf Df
  have e1 : ‖lam‖ ≤ ‖lam'‖ + ‖lam - lam'‖ := by simpa using norm_add_le lam' (lam - lam')
  have e2 : ‖U t‖ ≤ ‖U' t‖ + ‖U t - U' t‖ := by simpa using norm_add_le (U' t) (U t - U' t)
  have e3 : ‖U t‖ ^ 2 ≤ ‖U' t‖ ^ 2 + ‖U t ^ 2 - U' t ^ 2‖ := by
    have := norm_add_le (U' t ^ 2) (U t ^ 2 - U' t ^ 2)
    simpa [norm_pow] using this
  linarith

lemma Df_tri (U U' W : ℝ → ℂ) (lam lam' m : ℂ) (t : ℝ) :
    Df U U' lam lam' t ≤ Df U W lam m t + Df U' W lam' m t := by
  unfold Df
  have tri : ∀ x y z : ℂ, ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    intro x y z
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    rwa [norm_sub_rev z y] at this
  linarith [tri lam lam' m, tri (U t) (U' t) (W t), tri (U t ^ 2) (U' t ^ 2) (W t ^ 2)]

lemma Gf_cont {U : ℝ → ℂ} (hU : Continuous U) (lam : ℂ) : Continuous (Gf U lam) := by
  unfold Gf
  exact (continuous_const.add hU.norm).add (hU.norm.pow 2)

lemma Gf_int {a b : ℝ} {U : ℝ → ℂ} (lam : ℂ) (h1 : IntegrableOn U (Icc a b))
    (h2 : IntegrableOn (fun t => U t ^ 2) (Icc a b)) : IntegrableOn (Gf U lam) (Icc a b) := by
  have h2' : IntegrableOn (fun t => ‖U t‖ ^ 2) (Icc a b) := by
    have := h2.norm
    simp only [norm_pow] at this
    exact this
  have hc : IntegrableOn (fun _ : ℝ => (1 + ‖lam‖ : ℝ)) (Icc a b) :=
    continuous_const.integrableOn_Icc
  exact (hc.add h1.norm).add h2'

lemma Df_int {a b : ℝ} {U U' : ℝ → ℂ} (lam lam' : ℂ) (h1 : IntegrableOn U (Icc a b))
    (h2 : IntegrableOn (fun t => U t ^ 2) (Icc a b)) (h1' : IntegrableOn U' (Icc a b))
    (h2' : IntegrableOn (fun t => U' t ^ 2) (Icc a b)) :
    IntegrableOn (Df U U' lam lam') (Icc a b) := by
  have hc : IntegrableOn (fun _ : ℝ => (‖lam - lam'‖ : ℝ)) (Icc a b) :=
    continuous_const.integrableOn_Icc
  exact (hc.add (h1.sub h1').norm).add (h2.sub h2').norm

lemma sys_sub (U : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v w : ℂ × ℂ) :
    system U lam t v - system U lam t w = system U lam t (v - w) := by
  ext <;> simp [system] <;> ring

lemma sys_norm (U : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v : ℂ × ℂ) :
    ‖system U lam t v‖ ≤ Gf U lam t * ‖v‖ := by
  unfold Gf
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hv := norm_nonneg v
  have hl := norm_nonneg lam
  have hu := norm_nonneg (U t)
  simp only [system]
  rw [Prod.norm_mk]
  apply max_le
  · calc ‖U t * v.1 + v.2‖ ≤ ‖U t‖ * ‖v.1‖ + ‖v.2‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖U t‖ * ‖v‖ + ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hl hv, mul_nonneg (sq_nonneg ‖U t‖) hv]
  · calc ‖-(lam + U t ^ 2) * v.1 - U t * v.2‖
          ≤ (‖lam‖ + ‖U t‖ ^ 2) * ‖v.1‖ + ‖U t‖ * ‖v.2‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_pow])
      _ ≤ (‖lam‖ + ‖U t‖ ^ 2) * ‖v‖ + ‖U t‖ * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hl hv, mul_nonneg (sq_nonneg ‖U t‖) hv]

lemma sys_diff (U U' : ℝ → ℂ) (lam lam' : ℂ) (t : ℝ) (w : ℂ × ℂ) :
    ‖system U lam t w - system U' lam' t w‖ ≤ Df U U' lam lam' t * ‖w‖ := by
  unfold Df
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have hw := norm_nonneg w
  have hl := norm_nonneg (lam - lam')
  have hu := norm_nonneg (U t - U' t)
  have hu2 := norm_nonneg (U t ^ 2 - U' t ^ 2)
  have heq : system U lam t w - system U' lam' t w =
      ((U t - U' t) * w.1, -((lam - lam') + (U t ^ 2 - U' t ^ 2)) * w.1 - (U t - U' t) * w.2) := by
    ext <;> simp [system] <;> ring
  rw [heq, Prod.norm_mk]
  apply max_le
  · rw [norm_mul]
    calc ‖U t - U' t‖ * ‖w.1‖ ≤ ‖U t - U' t‖ * ‖w‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hl hw, mul_nonneg hu2 hw]
  · calc ‖-((lam - lam') + (U t ^ 2 - U' t ^ 2)) * w.1 - (U t - U' t) * w.2‖
          ≤ (‖lam - lam'‖ + ‖U t ^ 2 - U' t ^ 2‖) * ‖w.1‖ + ‖U t - U' t‖ * ‖w.2‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg]
          gcongr
          exact norm_add_le _ _
      _ ≤ (‖lam - lam'‖ + ‖U t ^ 2 - U' t ^ 2‖) * ‖w‖ + ‖U t - U' t‖ * ‖w‖ := by gcongr
      _ = _ := by ring

lemma sys_full (U U' : ℝ → ℂ) (lam lam' : ℂ) (t : ℝ) (v w : ℂ × ℂ) :
    ‖system U lam t v - system U' lam' t w‖ ≤
      Gf U lam t * ‖v - w‖ + Df U U' lam lam' t * ‖w‖ := by
  have : system U lam t v - system U' lam' t w =
      (system U lam t v - system U lam t w) + (system U lam t w - system U' lam' t w) := by abel
  rw [this, sys_sub]
  exact (norm_add_le _ _).trans (add_le_add (sys_norm _ _ _ _) (sys_diff _ _ _ _ _ _))

lemma sys_aesm {μ : Measure ℝ} {u : ℝ → ℂ} {v : ℝ → ℂ × ℂ} (lam : ℂ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t => system u lam t (v t)) μ := by
  unfold system
  exact ((hu.mul hv.fst).add hv.snd).prodMk
    (((aestronglyMeasurable_const.add (hu.pow 2)).neg.mul hv.fst).sub (hu.mul hv.snd))

lemma sys_contOn {U : ℝ → ℂ} {v : ℝ → ℂ × ℂ} {s : Set ℝ} (lam : ℂ) (hU : Continuous U)
    (hv : ContinuousOn v s) : ContinuousOn (fun t => system U lam t (v t)) s := by
  unfold system
  have h1 : ContinuousOn (fun t => (v t).1) s := continuous_fst.comp_continuousOn hv
  have h2 : ContinuousOn (fun t => (v t).2) s := continuous_snd.comp_continuousOn hv
  exact ((hU.continuousOn.mul h1).add h2).prodMk
    (((continuousOn_const.add (hU.continuousOn.pow 2)).neg.mul h1).sub (hU.continuousOn.mul h2))

lemma gronwall_step {a b C : ℝ} {f g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hf0 : ∀ t, 0 ≤ f t) (hC : 0 ≤ C)
    (hgf : IntegrableOn (fun t => g t * f t) (Icc a b))
    (hgi : IntegrableOn g (Icc a b))
    (hle : ∀ x ∈ Icc a b, f x ≤ C + ∫ t in a..x, g t * f t)
    {c x : ℝ} (hac : a ≤ c) (hcx : c ≤ x) (hxb : x ≤ b)
    (hsmall : ∫ t in c..x, g t ≤ 1/2) :
    C + ∫ t in a..x, g t * f t ≤ 2 * (C + ∫ t in a..c, g t * f t) := by
  have hmono : ∀ s ∈ Icc a x, ∫ t in a..s, g t * f t ≤ ∫ t in a..x, g t * f t := by
    intro s hs
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub hgf le_rfl hs.1 (hs.2.trans hxb))
      (ii_sub hgf (hs.1) hs.2 hxb)]
    have : 0 ≤ ∫ t in s..x, g t * f t :=
      intervalIntegral.integral_nonneg hs.2 (fun t _ => mul_nonneg (hg0 t) (hf0 t))
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub hgf le_rfl hac (hcx.trans hxb)) (ii_sub hgf hac hcx hxb)
  have hFx0 : 0 ≤ ∫ t in a..x, g t * f t :=
    intervalIntegral.integral_nonneg (hac.trans hcx) (fun t _ => mul_nonneg (hg0 t) (hf0 t))
  have h1 : ∫ t in c..x, g t * f t ≤ ∫ t in c..x, g t * (C + ∫ s in a..x, g s * f s) := by
    apply intervalIntegral.integral_mono_on hcx (ii_sub hgf hac hcx hxb)
    · exact (ii_sub hgi hac hcx hxb).mul_const _
    · intro t ht
      apply mul_le_mul_of_nonneg_left _ (hg0 t)
      have := hle t ⟨hac.trans ht.1, ht.2.trans hxb⟩
      have := hmono t ⟨hac.trans ht.1, ht.2⟩
      linarith
  rw [intervalIntegral.integral_mul_const] at h1
  have h2 : (∫ t in c..x, g t) * (C + ∫ s in a..x, g s * f s) ≤
      1/2 * (C + ∫ s in a..x, g s * f s) :=
    mul_le_mul_of_nonneg_right hsmall (by linarith)
  linarith

lemma gronwall {a b C S : ℝ} {f g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hf0 : ∀ t, 0 ≤ f t) (hC : 0 ≤ C)
    (hgi : IntegrableOn g (Icc a b)) (hfc : ContinuousOn f (Icc a b))
    (hS : ∫ t in a..b, g t ≤ S)
    (hle : ∀ x ∈ Icc a b, f x ≤ C + ∫ t in a..x, g t * f t) :
    ∀ x ∈ Icc a b, f x ≤ C * 2 ^ (⌈2 * S⌉₊ + 1) := by
  have hgf : IntegrableOn (fun t => g t * f t) (Icc a b) := hgi.mul_continuousOn hfc isCompact_Icc
  have claim : ∀ N : ℕ, ∀ x ∈ Icc a b, ∫ t in a..x, g t ≤ (N : ℝ) / 2 →
      C + ∫ t in a..x, g t * f t ≤ C * 2 ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      intro x hx hΦ
      have := gronwall_step hg0 hf0 hC hgf hgi hle le_rfl hx.1 hx.2 (by simp at hΦ; linarith)
      simp at this
      simp only [zero_add, pow_one]
      linarith
    | succ N ih =>
      intro x hx hΦ
      by_cases h : ∫ t in a..x, g t ≤ (N : ℝ) / 2
      · have := ih x hx h
        have h2 : C * 2 ^ (N + 1) ≤ C * 2 ^ (N + 1 + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hC
        linarith
      · push Not at h
        have hcont : ContinuousOn (fun y => ∫ t in a..y, g t) (Icc a x) := by
          have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g)
            (a := a) (b := x) (by rw [uIcc_of_le hx.1]; exact hgi.mono_set (Icc_subset_Icc le_rfl hx.2))
          rwa [uIcc_of_le hx.1] at this
        have hmem : (N : ℝ) / 2 ∈ Icc (∫ t in a..a, g t) (∫ t in a..x, g t) := by
          simp only [intervalIntegral.integral_same]
          exact ⟨by positivity, h.le⟩
        obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hx.1 hcont hmem
        simp only at hcv
        have hsub := intervalIntegral.integral_interval_sub_left
          (ii_sub hgi le_rfl hx.1 hx.2) (ii_sub hgi le_rfl hc.1 (hc.2.trans hx.2))
        have hstep := gronwall_step hg0 hf0 hC hgf hgi hle hc.1 hc.2 hx.2
          (by push_cast at hΦ; linarith)
        have := ih c ⟨hc.1, hc.2.trans hx.2⟩ hcv.le
        rw [pow_succ]
        linarith
  intro x hx
  have hΦ : ∫ t in a..x, g t ≤ ∫ t in a..b, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub hgi le_rfl hx.1 hx.2)
      (ii_sub hgi hx.1 hx.2 le_rfl)]
    have : 0 ≤ ∫ t in x..b, g t := intervalIntegral.integral_nonneg hx.2 (fun t _ => hg0 t)
    linarith
  have hceil : 2 * S ≤ (⌈2 * S⌉₊ : ℝ) := Nat.le_ceil _
  have := claim ⌈2 * S⌉₊ x hx (by linarith)
  linarith [hle x hx]

/-- L² convergence implies L¹ convergence on a finite measure. -/
lemma l1_conv {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
  have hc : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h2 := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le)
    (fun n => ?_)
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ((hf n).sub hg)

lemma sq_conv {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x ^ 2 - g x ^ 2) 1 μ) atTop (𝓝 0) := by
  have hg2 : MemLp (fun x => 2 * g x) 2 μ := hg.const_mul 2
  have hK : eLpNorm (fun x => 2 * g x) 2 μ ≠ ∞ := hg2.eLpNorm_ne_top
  have hlim : Tendsto (fun n => eLpNorm (f n - g) 2 μ *
      (eLpNorm (f n - g) 2 μ + eLpNorm (fun x => 2 * g x) 2 μ)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul h (Or.inr (by simpa using hK))
      (h.add tendsto_const_nhds) (Or.inr ENNReal.zero_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    (fun n => ?_)
  have hm1 : AEStronglyMeasurable (f n - g) μ := (hf n).sub hg.1
  have hm2 : AEStronglyMeasurable (fun x => f n x + g x) μ := (hf n).add hg.1
  have e1 : (fun x => f n x ^ 2 - g x ^ 2) = fun x => (f n - g) x * (fun x => f n x + g x) x := by
    ext x; simp; ring
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) hm1 hm2
    (fun x y : ℂ => x * y) 1 (Eventually.of_forall (fun x => by simp [nnnorm_mul]))
  rw [e1]
  refine hH.trans ?_
  rw [ENNReal.coe_one, one_mul]
  gcongr
  have e2 : (fun x => f n x + g x) = (f n - g) + fun x => 2 * g x := by
    ext x; simp; ring
  rw [e2]
  exact eLpNorm_add_le hm1 hg2.1 (by norm_num)

lemma intervalIntegral_norm_eq {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (Icc a b))) :
    ∫ t in a..b, ‖F t‖ = (eLpNorm F 1 (volume.restrict (Icc a b))).toReal := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_norm_eq_lintegral_enorm hF, eLpNorm_one_eq_lintegral_enorm]

lemma eLpNorm_tendsto_of_unif {a b : ℝ} {F : ℕ → ℝ → ℂ}
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, ‖F n x‖ ≤ η) :
    Tendsto (fun n => eLpNorm (F n) 2 (volume.restrict (Icc a b))) atTop (𝓝 0) := by
  set c : ℝ≥0∞ := (volume.restrict (Icc a b)) Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) with hc
  have hcne : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hlim : Tendsto (fun η : ℝ => c * ENNReal.ofReal η) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0:ℝ))))
      (Or.inr hcne)
    simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h1 := (ENNReal.tendsto_nhds_zero.1 hlim) ε hε
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h1
  have hη : 0 < r / 2 := by positivity
  filter_upwards [h (r / 2) hη] with n hn
  refine (eLpNorm_le_of_ae_bound (C := r / 2) ?_).trans (hr' ?_)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hn)
  · rw [Real.dist_eq, sub_zero, abs_of_pos hη]; linarith

lemma core {a b : ℝ} (hab : a < b) (B : BoundaryMap) (u : ℝ → ℂ) (U : ℕ → ℝ → ℂ)
    (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hUc : ∀ n, Continuous (U n))
    (hconv : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Icc a b))) atTop (𝓝 0))
    (lam : ℂ) (Λ : ℕ → ℂ) (hΛ : Tendsto Λ atTop (𝓝 lam))
    (V : ℕ → ℝ → Eigenstate) (hV : ∀ n, IsNormalizedEigenstate a b B (U n) (Λ n) (V n))
    (v₀ : Eigenstate) (hv0 : Tendsto (fun n => V n a) atTop (𝓝 v₀)) :
    ∃ v : ℝ → Eigenstate, v a = v₀ ∧ IsNormalizedEigenstate a b B u lam v ∧
      ConvergesOn a b V v := by
  have hab' : a ≤ b := hab.le
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab'
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab'
  -- integrability
  have hui : IntegrableOn u (Icc a b) := hu.integrable (by norm_num)
  have hu2i : IntegrableOn (fun t => u t ^ 2) (Icc a b) := by
    have := hu.integrable_mul hu
    have e : (fun t => u t ^ 2) = u * u := by ext t; simp [pow_two]
    rw [e]; exact this
  have hUi : ∀ n, IntegrableOn (U n) (Icc a b) := fun n => (hUc n).integrableOn_Icc
  have hU2i : ∀ n, IntegrableOn (fun t => U n t ^ 2) (Icc a b) :=
    fun n => ((hUc n).pow 2).integrableOn_Icc
  have hGi : ∀ n, IntegrableOn (Gf (U n) (Λ n)) (Icc a b) :=
    fun n => (Gf_cont (hUc n) (Λ n)).integrableOn_Icc
  have hDi : ∀ n, IntegrableOn (Df (U n) u (Λ n) lam) (Icc a b) :=
    fun n => Df_int (Λ n) lam (hUi n) (hU2i n) hui hu2i
  have hG0i : IntegrableOn (Gf u lam) (Icc a b) := Gf_int lam hui hu2i
  -- δ
  have hδ : Tendsto (fun n => ∫ t in a..b, Df (U n) u (Λ n) lam t) atTop (𝓝 0) := by
    have e : ∀ n, ∫ t in a..b, Df (U n) u (Λ n) lam t = (b - a) * ‖Λ n - lam‖ +
        (∫ t in a..b, ‖U n t - u t‖) + ∫ t in a..b, ‖U n t ^ 2 - u t ^ 2‖ := by
      intro n
      have i1 : IntervalIntegrable (fun t => ‖U n t - u t‖) volume a b :=
        ii_sub ((hUi n).sub hui).norm le_rfl hab' le_rfl
      have i2 : IntervalIntegrable (fun t => ‖U n t ^ 2 - u t ^ 2‖) volume a b :=
        ii_sub ((hU2i n).sub hu2i).norm le_rfl hab' le_rfl
      have i0 : IntervalIntegrable (fun _ : ℝ => ‖Λ n - lam‖) volume a b :=
        intervalIntegrable_const
      unfold Df
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const, smul_eq_mul]
      all_goals first | exact i0 | exact i1 | exact i2 | exact i0.add i1
    have t1 : Tendsto (fun n => (b - a) * ‖Λ n - lam‖) atTop (𝓝 0) := by
      have := ((hΛ.sub_const lam).norm).const_mul (b - a)
      simpa using this
    have t2 : Tendsto (fun n => ∫ t in a..b, ‖U n t - u t‖) atTop (𝓝 0) := by
      have h1 := l1_conv (fun n => (hUi n).aestronglyMeasurable) hu.1 hconv
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr (fun n => ?_)
      exact (intervalIntegral_norm_eq hab' ((hUi n).aestronglyMeasurable.sub hu.1)).symm
    have t3 : Tendsto (fun n => ∫ t in a..b, ‖U n t ^ 2 - u t ^ 2‖) atTop (𝓝 0) := by
      have h1 := sq_conv (fun n => (hUi n).aestronglyMeasurable) hu hconv
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr (fun n => ?_)
      exact (intervalIntegral_norm_eq hab'
        ((hU2i n).aestronglyMeasurable.sub hu2i.aestronglyMeasurable)).symm
    have := (t1.add t2).add t3
    simp only [add_zero] at this
    exact this.congr (fun n => (e n).symm)
  set δ : ℕ → ℝ := fun n => ∫ t in a..b, Df (U n) u (Λ n) lam t with hδdef
  -- S, K
  set S : ℝ := (∫ t in a..b, Gf u lam t) + 1 with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ ∫ t in a..b, Gf u lam t :=
      intervalIntegral.integral_nonneg hab' (fun t _ => Gf_nonneg u lam t)
    linarith
  have hGint : ∀ n, ∫ t in a..b, Gf (U n) (Λ n) t ≤ (∫ t in a..b, Gf u lam t) + δ n := by
    intro n
    rw [hδdef]
    simp only
    rw [← intervalIntegral.integral_add (ii_sub hG0i le_rfl hab' le_rfl)
      (ii_sub (hDi n) le_rfl hab' le_rfl)]
    exact intervalIntegral.integral_mono_on hab' (ii_sub (hGi n) le_rfl hab' le_rfl)
      ((ii_sub hG0i le_rfl hab' le_rfl).add (ii_sub (hDi n) le_rfl hab' le_rfl))
      (fun t _ => Gf_le _ _ _ _ t)
  have hev1 : ∀ᶠ n in atTop, ∫ t in a..b, Gf (U n) (Λ n) t ≤ S := by
    filter_upwards [hδ.eventually_lt_const zero_lt_one] with n hn
    have := hGint n
    simp only [hδdef] at this
    linarith
  set K : ℝ := 2 ^ (⌈2 * S⌉₊ + 1) with hK
  have hKpos : 0 < K := by positivity
  have hsc : ∀ n, ContinuousOn (fun t => system (U n) (Λ n) t (V n t)) (Icc a b) :=
    fun n => sys_contOn (Λ n) (hUc n) (hV n).1
  have hbound : ∀ n, ∫ t in a..b, Gf (U n) (Λ n) t ≤ S → ∀ x ∈ Icc a b, ‖V n x‖ ≤ K := by
    intro n hn
    have := gronwall (Gf_nonneg (U n) (Λ n)) (fun t => norm_nonneg (V n t)) zero_le_one (hGi n)
      (hV n).1.norm hn ?_
    · intro x hx; simpa using this x hx
    intro x hx
    rw [(hV n).2.2.2 x hx]
    refine (norm_add_le _ _).trans ?_
    rw [(hV n).2.1]
    gcongr
    apply intervalIntegral.norm_integral_le_of_norm_le hx.1
    · exact Eventually.of_forall (fun t _ => sys_norm _ _ _ _)
    · exact ii_sub ((hGi n).mul_continuousOn (hV n).1.norm isCompact_Icc) le_rfl hx.1 hx.2
  have hcauchy : ∀ n m, ∫ t in a..b, Gf (U n) (Λ n) t ≤ S → ∫ t in a..b, Gf (U m) (Λ m) t ≤ S →
      ∀ x ∈ Icc a b, ‖V n x - V m x‖ ≤ (‖V n a - V m a‖ + K * (δ n + δ m)) * K := by
    intro n m hn hm
    have hWc : ContinuousOn (fun t => V n t - V m t) (Icc a b) := (hV n).1.sub (hV m).1
    have hδn : 0 ≤ δ n :=
      intervalIntegral.integral_nonneg hab' (fun t _ => Df_nonneg (U n) u (Λ n) lam t)
    have hδm : 0 ≤ δ m :=
      intervalIntegral.integral_nonneg hab' (fun t _ => Df_nonneg (U m) u (Λ m) lam t)
    refine gronwall (Gf_nonneg (U n) (Λ n)) (fun t => norm_nonneg _)
      (by positivity) (hGi n) hWc.norm hn ?_
    intro x hx
    have hi_k : ∀ k, IntervalIntegrable (fun t => system (U k) (Λ k) t (V k t)) volume a x :=
      fun k => ii_sub ((hsc k).integrableOn_compact isCompact_Icc) le_rfl hx.1 hx.2
    rw [(hV n).2.2.2 x hx, (hV m).2.2.2 x hx]
    have e : V n a + (∫ t in a..x, system (U n) (Λ n) t (V n t)) -
        (V m a + ∫ t in a..x, system (U m) (Λ m) t (V m t)) =
        (V n a - V m a) + ∫ t in a..x,
          (system (U n) (Λ n) t (V n t) - system (U m) (Λ m) t (V m t)) := by
      rw [intervalIntegral.integral_sub (hi_k n) (hi_k m)]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hDsum : IntegrableOn (fun t => Df (U n) u (Λ n) lam t + Df (U m) u (Λ m) lam t)
        (Icc a b) := (hDi n).add (hDi m)
    have hbd : ‖∫ t in a..x, (system (U n) (Λ n) t (V n t) - system (U m) (Λ m) t (V m t))‖ ≤
        ∫ t in a..x, (Gf (U n) (Λ n) t * ‖V n t - V m t‖ +
          (Df (U n) u (Λ n) lam t + Df (U m) u (Λ m) lam t) * K) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hx.1
      · refine Eventually.of_forall (fun t ht => ?_)
        have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
        refine (sys_full _ _ _ _ _ _ _).trans ?_
        exact add_le_add le_rfl (mul_le_mul (Df_tri _ _ _ _ _ _ t) (hbound m hm t ht')
          (norm_nonneg _) (add_nonneg (Df_nonneg _ _ _ _ _) (Df_nonneg _ _ _ _ _)))
      · exact ii_sub (((hGi n).mul_continuousOn hWc.norm isCompact_Icc).add
          (hDsum.mul_const K)) le_rfl hx.1 hx.2
    rw [intervalIntegral.integral_add
      (ii_sub ((hGi n).mul_continuousOn hWc.norm isCompact_Icc) le_rfl hx.1 hx.2)
      (ii_sub (hDsum.mul_const K) le_rfl hx.1 hx.2), intervalIntegral.integral_mul_const] at hbd
    have hDx : ∫ t in a..x, (Df (U n) u (Λ n) lam t + Df (U m) u (Λ m) lam t) ≤ δ n + δ m := by
      refine (integral_le_whole hDsum
        (fun t => add_nonneg (Df_nonneg _ _ _ _ _) (Df_nonneg _ _ _ _ _)) hx).trans ?_
      rw [intervalIntegral.integral_add (ii_sub (hDi n) le_rfl hab' le_rfl)
        (ii_sub (hDi m) le_rfl hab' le_rfl)]
    have := mul_le_mul_of_nonneg_right hDx hKpos.le
    linarith
  -- uniform Cauchy
  have hUC : UniformCauchySeqOn V atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set η := ε / (4 * K * (1 + K)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hev1.and (Metric.tendsto_nhds.1 hv0 η hηpos)).and
      (hδ.eventually_lt_const hηpos))
    refine ⟨N, fun m hmN n hnN x hx => ?_⟩
    obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hN m hmN
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hN n hnN
    rw [dist_eq_norm]
    have hc := hcauchy m n hm1 hn1 x hx
    have hδm0 : 0 ≤ δ m := intervalIntegral.integral_nonneg hab' (fun t _ => Df_nonneg _ _ _ _ t)
    have hδn0 : 0 ≤ δ n := intervalIntegral.integral_nonneg hab' (fun t _ => Df_nonneg _ _ _ _ t)
    have hva : ‖V m a - V n a‖ < 2 * η := by
      have := dist_triangle_right (V m a) (V n a) v₀
      rw [dist_eq_norm] at this
      linarith
    have h1 : K * (δ m + δ n) < K * (2 * η) := by
      apply mul_lt_mul_of_pos_left _ hKpos
      simp only [hδdef] at hm3 hn3 ⊢
      linarith
    have h2 : (‖V m a - V n a‖ + K * (δ m + δ n)) * K < (2 * η + K * (2 * η)) * K :=
      mul_lt_mul_of_pos_right (by linarith) hKpos
    have h3 : (2 * η + K * (2 * η)) * K = ε / 2 := by
      rw [hη]; field_simp; ring
    linarith
  -- the limit
  have hlim : ∀ x ∈ Icc a b, ∃ y, Tendsto (fun n => V n x) atTop (𝓝 y) := fun x hx =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq hx)
  set v : ℝ → Eigenstate := fun x => limUnder atTop (fun n => V n x) with hvdef
  have hvx : ∀ x ∈ Icc a b, Tendsto (fun n => V n x) atTop (𝓝 (v x)) :=
    fun x hx => tendsto_nhds_limUnder (hlim x hx)
  have hunif : TendstoUniformlyOn V v atTop (Icc a b) := hUC.tendstoUniformlyOn_of_tendsto hvx
  have hva : v a = v₀ := tendsto_nhds_unique (hvx a ha) hv0
  have hvc : ContinuousOn v (Icc a b) :=
    hunif.continuousOn (Frequently.of_forall (fun n => (hV n).1))
  have hvK : ∀ x ∈ Icc a b, ‖v x‖ ≤ K := fun x hx =>
    le_of_tendsto (hvx x hx).norm (hev1.mono (fun n hn => hbound n hn x hx))
  have hnorm : ‖v a‖ = 1 := by
    have h1 := (hvx a ha).norm
    have h2 : (fun n => ‖V n a‖) = fun _ => (1 : ℝ) := funext fun n => (hV n).2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hB : B (v a, v b) = 0 := by
    have h1 : Tendsto (fun n => B (V n a, V n b)) atTop (𝓝 (B (v a, v b))) :=
      (B.continuous.tendsto _).comp ((hvx a ha).prodMk_nhds (hvx b hb))
    have h2 : (fun n => B (V n a, V n b)) = fun _ => 0 := funext fun n => (hV n).2.2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hvm : AEStronglyMeasurable v (volume.restrict (Icc a b)) :=
    hvc.aestronglyMeasurable measurableSet_Icc
  have hsysv : IntegrableOn (fun t => system u lam t (v t)) (Icc a b) := by
    refine Integrable.mono' (hG0i.mul_const K) (sys_aesm lam hu.1 hvm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (sys_norm u lam t (v t)).trans
      (mul_le_mul_of_nonneg_left (hvK t ht) (Gf_nonneg _ _ _))
  have hint : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, system u lam t (v t) := by
    intro x hx
    have hT : Tendsto (fun n => ∫ t in a..x, system (U n) (Λ n) t (V n t)) atTop
        (𝓝 (∫ t in a..x, system u lam t (v t))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set η := ε / (S + K + 1) with hη
      have hηpos : 0 < η := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (((Metric.tendstoUniformlyOn_iff.1 hunif η hηpos).and
        (hδ.eventually_lt_const hηpos)).and hev1)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hN n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (ii_sub ((hsc n).integrableOn_compact isCompact_Icc) le_rfl hx.1 hx.2)
        (ii_sub hsysv le_rfl hx.1 hx.2)]
      have hb1 : ‖∫ t in a..x, (system (U n) (Λ n) t (V n t) - system u lam t (v t))‖ ≤
          ∫ t in a..x, (Gf (U n) (Λ n) t * η + Df (U n) u (Λ n) lam t * K) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hx.1
        · refine Eventually.of_forall (fun t ht => ?_)
          have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
          refine (sys_full _ _ _ _ _ _ _).trans ?_
          gcongr
          · exact Gf_nonneg _ _ _
          · rw [← dist_eq_norm, dist_comm]; exact (hu1 t ht').le
          · exact Df_nonneg _ _ _ _ _
          · exact hvK t ht'
        · exact ii_sub (((hGi n).mul_const η).add ((hDi n).mul_const K)) le_rfl hx.1 hx.2
      rw [intervalIntegral.integral_add (ii_sub ((hGi n).mul_const η) le_rfl hx.1 hx.2)
        (ii_sub ((hDi n).mul_const K) le_rfl hx.1 hx.2), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const] at hb1
      have hGx : ∫ t in a..x, Gf (U n) (Λ n) t ≤ S :=
        (integral_le_whole (hGi n) (Gf_nonneg _ _) hx).trans hu3
      have hDx : ∫ t in a..x, Df (U n) u (Λ n) lam t ≤ δ n :=
        integral_le_whole (hDi n) (Df_nonneg _ _ _ _) hx
      have e1 := mul_le_mul_of_nonneg_right hGx hηpos.le
      have e2 := mul_le_mul_of_nonneg_right hDx hKpos.le
      have e3 : δ n * K < η * K := mul_lt_mul_of_pos_right hu2 hKpos
      have e4 : η * S + η * K + η = ε := by rw [hη]; field_simp
      nlinarith
    have hV_lim : Tendsto (fun n => V n x) atTop
        (𝓝 (v₀ + ∫ t in a..x, system u lam t (v t))) := by
      refine (hv0.add hT).congr (fun n => ?_)
      exact ((hV n).2.2.2 x hx).symm
    rw [hva]
    exact tendsto_nhds_unique (hvx x hx) hV_lim
  have hL2 : Tendsto (fun n => eLpNorm (fun x => (V n x).1 - (v x).1) 2
      (volume.restrict (Icc a b))) atTop (𝓝 0) := by
    apply eLpNorm_tendsto_of_unif
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif η hη] with n hn x hx
    have := hn x hx
    rw [dist_comm, dist_eq_norm] at this
    have h2 : ‖(V n x - v x).1‖ ≤ ‖V n x - v x‖ := norm_fst_le _
    rw [Prod.fst_sub] at h2
    linarith
  exact ⟨v, hva, ⟨hvc, hnorm, hB, hint⟩, hunif, hL2⟩

end MO464411

theorem OMA.solution : type_of% @OMA.S_mo_464411.main := by
  intro a b hab B u U μ hu hU hUL hconv lam Λ hΛ V hV
  refine ⟨?_, fun v₀ hv0 => MO464411.core hab B u U hu (fun n => (hU n).continuous) hconv lam Λ hΛ
    V hV v₀ hv0⟩
  obtain ⟨v₀, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : OMA.S_mo_464411.Eigenstate) 1).tendsto_subseq
      (x := fun n => V n a) (fun n => by simp [(hV n).2.1])
  obtain ⟨v, -, hv, hconvv⟩ := MO464411.core hab B u (U ∘ φ) hu
    (fun n => (hU (φ n)).continuous) (hconv.comp hφ.tendsto_atTop) lam (Λ ∘ φ)
    (hΛ.comp hφ.tendsto_atTop) (V ∘ φ) (fun n => hV (φ n)) v₀ hlim
  exact ⟨v, φ, hφ, hv, hconvv⟩

import OMAStatements.S_mo_27334

open Filter Topology MeasureTheory Set
open scoped ContDiff

namespace OMA.P27334
open OMA.S_mo_27334

lemma FL (a b K : ℝ → ℝ) (C : ℝ) (ha : Integrable a) (has : HasCompactSupport a)
    (hb : LocallyIntegrable b) (hK : Measurable K) (hKb : ∀ y, |K y| ≤ C)
    (hKs : HasCompactSupport K) :
    ∫ x, a x * ∫ y, b y * K (x - y) = ∫ y, b y * ∫ x, a x * K (x - y) := by
  obtain ⟨R1, hR1⟩ : ∃ R, tsupport a ⊆ Metric.closedBall 0 R :=
    has.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ : ∃ R, tsupport K ⊆ Metric.closedBall 0 R :=
    hKs.isCompact.isBounded.subset_closedBall 0
  set S := Metric.closedBall (0:ℝ) (R1 + R2)
  have hSb : Integrable (S.indicator b) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact hb.integrableOn_isCompact (isCompact_closedBall _ _)
  have hint : Integrable (Function.uncurry fun x y => a x * (b y * K (x - y)))
      (volume.prod volume) := by
    have hg : Integrable (fun z : ℝ × ℝ => |a z.1| * (C * |S.indicator b z.2|))
        (volume.prod volume) :=
      Integrable.mul_prod ha.abs (hSb.abs.const_mul C)
    refine hg.mono' ?_ ?_
    · refine (ha.aestronglyMeasurable.comp_fst).mul ?_
      refine (hb.aestronglyMeasurable.comp_snd).mul ?_
      exact (hK.comp measurable_sub).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      obtain ⟨x, y⟩ := z
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
      by_cases hx : a x = 0
      · simp [hx]
      by_cases hxy : K (x - y) = 0
      · simp [hxy]
        have : 0 ≤ C := le_trans (abs_nonneg _) (hKb 0)
        positivity
      have hxs : x ∈ tsupport a := subset_tsupport _ hx
      have hys : x - y ∈ tsupport K := subset_tsupport _ hxy
      have h1 := hR1 hxs
      have h2 := hR2 hys
      have hyS : y ∈ S := by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, S] at h1 h2 ⊢
        linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm y x]
      rw [indicator_of_mem hyS, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _)
  have := integral_integral_swap hint
  calc ∫ x, a x * ∫ y, b y * K (x - y) = ∫ x, ∫ y, a x * (b y * K (x - y)) := by
        congr 1; ext x; rw [integral_const_mul]
    _ = ∫ y, ∫ x, a x * (b y * K (x - y)) := this
    _ = ∫ y, b y * ∫ x, a x * K (x - y) := by
        congr 1; ext y; rw [← integral_const_mul]; congr 1; ext x; ring

noncomputable def Kh (h : ℝ) : ℝ → ℝ := Set.indicator (Set.Ico (-h) h) (fun _ => 1 / (2 * h))

lemma Kh_meas (h : ℝ) : Measurable (Kh h) :=
  measurable_const.indicator measurableSet_Ico

lemma Kh_bdd {h : ℝ} (hh : 0 < h) (y : ℝ) : |Kh h y| ≤ 1 / (2 * h) := by
  unfold Kh
  by_cases hy : y ∈ Ico (-h) h
  · rw [indicator_of_mem hy, abs_of_pos (by positivity)]
  · rw [indicator_of_notMem hy]; simp; positivity

lemma Kh_supp (h : ℝ) : HasCompactSupport (Kh h) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -h) (b := h)) fun y hy => ?_
  unfold Kh
  exact indicator_of_notMem (fun h' => hy (Ico_subset_Icc_self h')) _

lemma Kh_int (h : ℝ) : Integrable (Kh h) :=
  (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))

lemma lemI {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (t : ℝ) :
    (1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f τ = ∫ τ, f τ * Kh h (t - τ) := by
  have : (fun τ => f τ * Kh h (t - τ)) =
      (Ioc (t - h) (t + h)).indicator (fun τ => (1 / (2 * h)) * f τ) := by
    ext τ
    unfold Kh
    by_cases hτ : τ ∈ Ioc (t - h) (t + h)
    · have : t - τ ∈ Ico (-h) h := by
        simp only [mem_Ioc, mem_Ico] at hτ ⊢; constructor <;> linarith
      rw [indicator_of_mem hτ, indicator_of_mem this]; ring
    · have : t - τ ∉ Ico (-h) h := by
        simp only [mem_Ioc, mem_Ico, not_and_or, not_le, not_lt] at hτ ⊢
        rcases hτ with h1 | h1
        · right; linarith
        · left; linarith
      rw [indicator_of_notMem hτ, indicator_of_notMem this]; ring
  rw [this, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith),
    integral_const_mul]

lemma test_cont {φ : ℝ → ℝ} (hφ : IsTest φ) : Continuous φ := hφ.1.continuous

lemma test_int {φ : ℝ → ℝ} (hφ : IsTest φ) : Integrable φ :=
  (test_cont hφ).integrable_of_hasCompactSupport hφ.2

lemma test_shift {φ : ℝ → ℝ} (hφ : IsTest φ) (c : ℝ) : IsTest (fun x => φ (x - c)) := by
  refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact hφ.2.comp_homeomorph (Homeomorph.subRight c)

lemma test_deriv {φ : ℝ → ℝ} (hφ : IsTest φ) : IsTest (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp hφ.1).2, hφ.2.deriv⟩

lemma pair_int {f g : ℝ → ℝ} (hf : LocallyIntegrable f) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  hf.integrable_smul_right_of_hasCompactSupport hg hgs

lemma P_eq {f φ : ℝ → ℝ} (hf : LocallyIntegrable f) (hφ : IsTest φ) {h : ℝ} (hh : 0 < h) :
    ∫ t, φ t * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f τ) =
      ∫ τ, f τ * ∫ t, φ t * Kh h (t - τ) := by
  simp_rw [lemI hh f]
  exact FL φ f (Kh h) _ (test_int hφ) hφ.2 hf (Kh_meas h) (Kh_bdd hh) (Kh_supp h)

lemma A_deriv {ψ : ℝ → ℝ} (hψ : IsTest ψ) {h : ℝ} (hh : 0 < h) (τ : ℝ) :
    ∫ t, deriv ψ (t - h) * Kh h (t - τ) = (ψ τ - ψ (τ - 2 * h)) / (2 * h) := by
  have : (fun t => deriv ψ (t - h) * Kh h (t - τ)) =
      (Ico (τ - h) (τ + h)).indicator (fun t => (1 / (2 * h)) * deriv ψ (t - h)) := by
    ext t
    unfold Kh
    by_cases ht : t ∈ Ico (τ - h) (τ + h)
    · have : t - τ ∈ Ico (-h) h := by
        simp only [mem_Ico] at ht ⊢; constructor <;> linarith
      rw [indicator_of_mem ht, indicator_of_mem this]; ring
    · have : t - τ ∉ Ico (-h) h := by
        simp only [mem_Ico, not_and_or, not_le, not_lt] at ht ⊢
        rcases ht with h1 | h1
        · left; linarith
        · right; linarith
      rw [indicator_of_notMem ht, indicator_of_notMem this]; ring
  have hd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hcd : Continuous (deriv ψ) := (test_deriv hψ).1.continuous
  rw [this, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (t - h))]
  · have e1 : τ + h - h = τ := by ring
    have e2 : τ - h - h = τ - 2 * h := by ring
    simp only [e1, e2]; field_simp
  · intro x _
    exact (hd (x - h)).hasDerivAt.comp_sub_const x h
  · exact (hcd.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _

lemma A_shift (ψ : ℝ → ℝ) (h c x : ℝ) :
    ∫ s, Kh h (c - s) * ψ (x - s) = ∫ t, ψ (t - c) * Kh h (t - x) := by
  have := integral_sub_left_eq_self (fun t => ψ (t - c) * Kh h (t - x)) volume (x + c)
  rw [← this]
  congr 1; ext s
  have e1 : x + c - s - c = x - s := by ring
  have e2 : x + c - s - x = c - s := by ring
  simp only [e1, e2]; ring

lemma rho_int_one {h : ℝ} (hh : 0 < h) (c : ℝ) : ∫ s, Kh h (c - s) = 1 := by
  rw [integral_sub_left_eq_self (Kh h) volume c]
  unfold Kh
  rw [integral_indicator measurableSet_Ico, setIntegral_const]
  simp
  rw [max_eq_left (by linarith)]
  field_simp; ring


lemma rho_supp {h c s : ℝ} (hs : Kh h (c - s) ≠ 0) : s ∈ Icc (c - h) (c + h) := by
  unfold Kh at hs
  by_cases hm : c - s ∈ Ico (-h) h
  · simp only [mem_Ico] at hm; constructor <;> linarith [hm.1, hm.2]
  · exact absurd (indicator_of_notMem hm _) hs

lemma rho_int (h c : ℝ) : Integrable (fun s => Kh h (c - s)) := (Kh_int h).comp_sub_left c

lemma rho_hcs (h c : ℝ) : HasCompactSupport (fun s => Kh h (c - s)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c - h) (b := c + h)) fun s hs => ?_
  by_contra hne
  exact hs (rho_supp hne)

lemma F_cont {f ψ : ℝ → ℝ} (hf : LocallyIntegrable f) (hψ : IsTest ψ) :
    Continuous (fun s => ∫ x, f x * ψ (x - s)) := by
  have hc : Continuous (fun y => ψ (-y)) := (test_cont hψ).comp continuous_neg
  have hs : HasCompactSupport (fun y => ψ (-y)) := hψ.2.comp_homeomorph (Homeomorph.neg ℝ)
  have := hs.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hc
  convert this using 1
  ext s
  simp [convolution_def, neg_sub]

end OMA.P27334

open OMA.P27334 OMA.S_mo_27334

theorem OMA.solution : type_of% @OMA.S_mo_27334.main := by
  intro f lam0 hf ⟨U, hU, _⟩ ψ hψ
  obtain ⟨δ, hδpos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  simp only [mem_Ioi] at hδpos
  have hδ' : ∀ h ∈ Ioo 0 δ, ∀ φ : ℝ → ℝ, IsTest φ →
      Tendsto (fun l : ℝ => ∫ t : ℝ, φ t * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f l τ))
        (𝓝[≠] lam0) (𝓝 (U h φ)) := fun h hh => hδ hh
  set T : ℝ → ℝ := fun l => ∫ t, f l t * ψ t with hTdef
  set F : ℝ → ℝ → ℝ := fun l s => ∫ x, f l x * ψ (x - s) with hFdef
  set g : ℝ → ℝ → ℝ := fun l s => T l - F l s with hgdef
  have hFc : ∀ l, Continuous (F l) := fun l => F_cont (hf l) hψ
  have hgc : ∀ l, Continuous (g l) := fun l => continuous_const.sub (hFc l)
  -- C1
  have C1 : ∀ s ∈ Ioo 0 (2 * δ), ∃ L, Tendsto (fun l => g l s) (𝓝[≠] lam0) (𝓝 L) := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    set h := s / 2 with hhdef
    have hh : h ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
    have hφ : IsTest (fun x => deriv ψ (x - h)) := test_shift (test_deriv hψ) h
    have hT := hδ' h hh _ hφ
    refine ⟨s * U h (fun x => deriv ψ (x - h)), ?_⟩
    have key : ∀ l, (∫ t, deriv ψ (t - h) * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f l τ))
        = g l s / s := by
      intro l
      rw [P_eq (hf l) hφ hh.1]
      simp_rw [A_deriv hψ hh.1]
      have e : 2 * h = s := by rw [hhdef]; ring
      rw [e]
      simp_rw [mul_div_assoc', mul_sub]
      rw [integral_div, integral_sub (pair_int (hf l) (test_cont hψ) hψ.2)
        (pair_int (hf l) ((test_shift hψ s).1.continuous) (test_shift hψ s).2)]
    have := hT.const_mul s
    refine this.congr fun l => ?_
    rw [key l]; field_simp
  -- Baire
  let E : Option ℕ → Set ℝ := fun o => o.elim (Ioo 0 (2 * δ))ᶜ
    (fun N => ⋂ l ∈ {l : ℝ | l ≠ lam0 ∧ |l - lam0| < 1 / ((N : ℝ) + 1)}, {s | |g l s| ≤ N})
  have hEc : ∀ o, IsClosed (E o) := by
    intro o
    cases o with
    | none => exact isOpen_Ioo.isClosed_compl
    | some N =>
      exact isClosed_biInter fun l _ => isClosed_le (hgc l).abs continuous_const
  have hEu : ⋃ o, E o = univ := by
    refine eq_univ_of_forall fun s => ?_
    by_cases hs : s ∈ Ioo 0 (2 * δ)
    · obtain ⟨L, hL⟩ := C1 s hs
      have hev := hL.eventually (Metric.closedBall_mem_nhds L one_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hε'⟩ := hev
      obtain ⟨N, hN⟩ := exists_nat_gt (max (|L| + 1) (1 / ε))
      refine mem_iUnion.2 ⟨some N, ?_⟩
      simp only [E, Option.elim, mem_iInter, mem_ofPred_eq]
      intro l ⟨hl1, hl2⟩
      have hNe : 1 / ((N : ℝ) + 1) < ε := by
        have h1 : 1 / ε < N + 1 := by linarith [le_max_right (|L| + 1) (1 / ε)]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at h1
        linarith
      have := hε' (by rw [Real.dist_eq]; linarith) hl1
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (g l s) L
      linarith [le_max_left (|L| + 1) (1 / ε)]
    · exact mem_iUnion.2 ⟨none, hs⟩
  have hdense := dense_iUnion_interior_of_closed hEc hEu
  obtain ⟨c, hcI, hcU⟩ := hdense.inter_open_nonempty (Ioo 0 (2 * δ)) isOpen_Ioo
    ⟨δ, hδpos, by linarith⟩
  obtain ⟨o, hco⟩ := mem_iUnion.1 hcU
  cases o with
  | none => exact absurd hcI (interior_subset hco)
  | some N =>
  have hopen : IsOpen (interior (E (some N)) ∩ Ioo 0 (2 * δ)) := isOpen_interior.inter isOpen_Ioo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen c ⟨hco, hcI⟩
  set h := min (r / 2) (δ / 2) with hhdef
  have hhpos : 0 < h := by positivity
  have hhr : h < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hhδ : h ∈ Ioo 0 δ := ⟨hhpos, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hIcc : ∀ s ∈ Icc (c - h) (c + h), s ∈ E (some N) ∧ s ∈ Ioo 0 (2 * δ) := by
    intro s hs
    have : s ∈ Metric.ball c r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have := hball this
    exact ⟨interior_subset this.1, this.2⟩
  set ρ : ℝ → ℝ := fun s => Kh h (c - s) with hρdef
  have hρm : Measurable ρ := (Kh_meas h).comp (measurable_const.sub measurable_id)
  set G : ℝ → ℝ := fun s => limUnder (𝓝[≠] lam0) (fun l => g l s)
  have DCT : Tendsto (fun l => ∫ s, ρ s * g l s) (𝓝[≠] lam0) (𝓝 (∫ s, ρ s * G s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |ρ s| * N) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun l => hρm.aestronglyMeasurable.mul (hgc l).aestronglyMeasurable
    · have hev : ∀ᶠ l in 𝓝[≠] lam0, l ≠ lam0 ∧ |l - lam0| < 1 / ((N : ℝ) + 1) := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        exact ⟨1 / ((N : ℝ) + 1), by positivity, fun l hl hl' => ⟨hl', by rwa [← Real.dist_eq]⟩⟩
      refine hev.mono fun l hl => Eventually.of_forall fun s => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hρs : ρ s = 0
      · simp [hρs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := (hIcc s (rho_supp hρs)).1
      simp only [E, Option.elim, mem_iInter, mem_ofPred_eq] at this
      exact this l hl
    · exact (rho_int h c).abs.mul_const _
    · refine Eventually.of_forall fun s => ?_
      by_cases hρs : ρ s = 0
      · simp only [hρs, zero_mul]; exact tendsto_const_nhds
      exact (tendsto_nhds_limUnder (C1 s (hIcc s (rho_supp hρs)).2)).const_mul (ρ s)
  obtain ⟨Cψ, hCψ⟩ := (test_cont hψ).bounded_above_of_compact_support hψ.2
  have ident : ∀ l, T l = (∫ s, ρ s * g l s) +
      ∫ t, (fun x => ψ (x - c)) t * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f l τ) := by
    intro l
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := c - h) (b := c + h)).exists_bound_of_continuousOn
      (hFc l).continuousOn
    have hiF : Integrable (fun s => ρ s * F l s) := by
      refine ((rho_int h c).abs.mul_const |M|).mono' (hρm.aestronglyMeasurable.mul
        (hFc l).aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      by_cases hρs : ρ s = 0
      · simp [hρs]; positivity
      exact mul_le_mul_of_nonneg_left ((hM s (rho_supp hρs)).trans (le_abs_self M)) (abs_nonneg _)
    have h1 : ∫ s, ρ s * g l s = T l - ∫ s, ρ s * F l s := by
      simp only [hgdef, mul_sub]
      rw [integral_sub ((rho_int h c).mul_const _) hiF, integral_mul_const, rho_int_one hhpos,
        one_mul]
    have h2 : ∫ s, ρ s * F l s =
        ∫ t, (fun x => ψ (x - c)) t * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f l τ) := by
      rw [P_eq (hf l) (test_shift hψ c) hhpos]
      have hfl := FL ρ (f l) (fun z => ψ (-z)) Cψ (rho_int h c) (rho_hcs h c) (hf l)
        ((test_cont hψ).comp continuous_neg).measurable (fun y => by
          have := hCψ (-y); rwa [Real.norm_eq_abs] at this)
        (hψ.2.comp_homeomorph (Homeomorph.neg ℝ))
      simp only [neg_sub] at hfl
      simp only [hFdef, hρdef]
      rw [hfl]
      congr 1; ext x
      rw [A_shift]
    rw [h1, h2]; ring
  refine ⟨(∫ s, ρ s * G s) + U h (fun x => ψ (x - c)), ?_⟩
  have := DCT.add (hδ' h hhδ _ (test_shift hψ c))
  refine this.congr fun l => ?_
  rw [ident l]

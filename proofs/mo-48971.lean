import OMAStatements.S_mo_48971

/-!
# Time averages and the selected endpoint distribution

Source: https://mathoverflow.net/questions/48971
Credit: @asieke. See the statement for the discussion of Bakhtin
and Tuckwell. We maximize finite-time occupation averages and apply
Riesz representation and compactness. For selection, the two moment
identities give a pair of monotone bounds on the limiting weight.
-/

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal
open OMA.S_mo_48971
noncomputable section
namespace EndLaws

variable {P : Flow} {μ ν : Law} {f b a : Test} {x : I} {K C L s t T p ε : ℝ}

lemma coord_bounds (x : I) : 0 ≤ coord x ∧ coord x ≤ 1 := x.property

lemma spread_formula (x : I) : spread x = coord x * (1 - coord x) := rfl

lemma spread_nonneg (x : I) : 0 ≤ spread x := by
  rw [spread_formula]
  exact mul_nonneg (coord_bounds x).1 (sub_nonneg.mpr (coord_bounds x).2)

lemma spread_le (x : I) : spread x ≤ 1 := by
  rw [spread_formula]
  nlinarith [(coord_bounds x).2, sq_nonneg (coord x)]

lemma spread_zero (x : I) : spread x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [spread_formula, mul_eq_zero, sub_eq_zero]
  constructor
  · exact fun h => h.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e.symm)
  rintro (rfl | rfl)
  · exact Or.inl rfl
  exact Or.inr rfl

lemma op_const (P : Flow) (ht : 0 ≤ t) (c : ℝ) :
    P.op t (c • (1:Test)) = c • (1:Test) := by rw [map_smul, P.unital t ht]

lemma op_pos (P : Flow) (ht : 0 ≤ t) (hf : ∀ x, 0 ≤ f x) (x : I) :
    0 ≤ P.op t f x := by
  have hh := P.positive t ht (show (0:Test) ≤ f from hf) x
  rwa [map_zero] at hh

lemma op_range (P : Flow) (ht : 0 ≤ t) (x : I) :
    P.op t coord x ∈ Icc (0:ℝ) 1 := by
  refine ⟨op_pos P ht (fun y => (coord_bounds y).1) x, ?_⟩
  have hh := P.positive t ht (show coord ≤ (1:Test) from fun y => (coord_bounds y).2) x
  rwa [P.unital t ht] at hh

lemma op_abs (P : Flow) (ht : 0 ≤ t) {g : Test} (hh : ∀ y, |f y| ≤ g y) (x : I) :
    |P.op t f x| ≤ P.op t g x := by
  apply abs_le.mpr
  have hh₁ := P.positive t ht (show -g ≤ f from fun y => (abs_le.mp (hh y)).1) x
  rw [map_neg] at hh₁
  exact ⟨hh₁, P.positive t ht (show f ≤ g from fun y => (abs_le.mp (hh y)).2) x⟩

lemma op_norm (P : Flow) (ht : 0 ≤ t) (f : Test) (x : I) : |P.op t f x| ≤ ‖f‖ := by
  have h := op_abs (f := f) (g := ‖f‖ • (1:Test)) P ht (by
    intro y
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) x
  simpa [op_const P ht] using h

lemma op_cont (P : Flow) (f : Test) (x : I) : Continuous (fun t => P.op t f x) :=
  (P.time f).eval continuous_const

lemma test_integrable (μ : Law) (f : Test) : Integrable f (μ : Measure I) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mean_mono (μ : Law) {f g : Test} (h : f ≤ g) : mean μ f ≤ mean μ g :=
  integral_mono (test_integrable μ f) (test_integrable μ g) h

lemma mean_const (μ : Law) (c : ℝ) : mean μ (c • (1:Test)) = c := by
  simp [mean]

lemma mean_bound (μ : Law) (f : Test) : ‖mean μ f‖ ≤ ‖f‖ := by
  apply (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)).trans
  simp

def expect (μ : Law) : Test →L[ℝ] ℝ :=
  (show Test →ₗ[ℝ] ℝ from {
    toFun := mean μ
    map_add' f g := integral_add (test_integrable μ f) (test_integrable μ g)
    map_smul' c f := integral_smul c f
  }).mkContinuous 1 (fun f => by rw [one_mul]; exact mean_bound μ f)

lemma expect_apply (μ : Law) (f : Test) : expect μ f = mean μ f := rfl

lemma mean_cont (f : Test) : Continuous (fun μ : Law => mean μ f) :=
  ProbabilityMeasure.continuous_integral_continuousMap f

lemma invariant_closed (P : Flow) : IsClosed {μ | stationary P μ} := by
  simp only [stationary, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun f => isClosed_eq (mean_cont _) (mean_cont _)

lemma average_apply (P : Flow) (f : Test) (T : ℝ) (x : I) :
    average P f T x = T⁻¹ * ∫ t in (0:ℝ)..T, P.op t f x := by
  have hi := (P.time f).intervalIntegrable (0:ℝ) T (μ := volume)
  have he := (ContinuousMap.evalCLM ℝ (M := ℝ) x).intervalIntegral_comp_comm hi
  exact congrArg (fun z => T⁻¹ * z) he.symm

lemma average_add (P : Flow) (f g : Test) (T : ℝ) :
    average P (f+g) T = average P f T + average P g T := by
  unfold OMA.S_mo_48971.average
  simp only [map_add]
  rw [intervalIntegral.integral_add ((P.time f).intervalIntegrable _ _)
    ((P.time g).intervalIntegrable _ _), smul_add]

lemma average_smul (P : Flow) (c : ℝ) (f : Test) (T : ℝ) :
    average P (c • f) T = c • average P f T := by
  unfold OMA.S_mo_48971.average
  simp only [map_smul]
  rw [intervalIntegral.integral_smul, smul_comm]

lemma average_mono (P : Flow) (hT : 0 < T) : Monotone (fun f => average P f T) := by
  intro f g hfg x
  change average P f T x ≤ average P g T x
  rw [average_apply, average_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact intervalIntegral.integral_mono_on hT.le
    ((op_cont P f x).intervalIntegrable _ _) ((op_cont P g x).intervalIntegrable _ _)
    (fun u hu => P.positive u hu.1 hfg x)

lemma average_one (P : Flow) (hT : 0 < T) : average P 1 T = 1 := by
  ext x
  rw [average_apply]
  have h : (∫ t in (0:ℝ)..T, P.op t 1 x) = ∫ _t in (0:ℝ)..T, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro u hu
    change P.op u 1 x = 1
    rw [P.unital u hu.1]
    rfl
  rw [h, intervalIntegral.integral_const]
  simp [hT.ne']

lemma average_le (P : Flow) (f : Test) (T : ℝ) (x : I) :
    average P f T x ≤ upper P f T :=
  (isCompact_range (average P f T).continuous).isGreatest_sSup (range_nonempty _) |>.2
    (mem_range_self x)

lemma average_max (P : Flow) (f : Test) (T : ℝ) :
    ∃ x : I, average P f T x = upper P f T :=
  (isCompact_range (average P f T).continuous).sSup_mem (range_nonempty _)

lemma mean_average (hs : stationary P μ) (f : Test) (hT : 0 < T) :
    mean μ (average P f T) = mean μ f := by
  rw [← expect_apply, OMA.S_mo_48971.average, map_smul,
    ← (expect μ).intervalIntegral_comp_comm ((P.time f).intervalIntegrable _ _)]
  have hi : (∫ t in (0:ℝ)..T, expect μ (P.op t f)) = ∫ _t in (0:ℝ)..T, mean μ f := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t ht => hs t ht.1 f
  rw [hi, intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ hT.ne']

lemma mean_le_upper (hs : stationary P μ) (f : Test) (hT : 0 < T) :
    mean μ f ≤ upper P f T := by
  rw [← mean_average hs f hT]
  apply (mean_mono μ (g := upper P f T • (1:Test)) _).trans (mean_const μ _).le
  intro x
  simpa using average_le P f T x

lemma chunk (P : Flow) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Test) (x : I) :
    |∫ u in t..t+s, P.op u f x| ≤ ‖f‖ * s := by
  rw [← Real.norm_eq_abs]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => P.op u f x) (C := ‖f‖) (a := t) (b := t+s) (fun u hu => by
      rw [uIoc_of_le (le_add_of_nonneg_right hs)] at hu
      exact op_norm P (ht.trans hu.1.le) f x)
  simpa [abs_of_nonneg hs] using he

lemma shift (P : Flow) (f : Test) (hs : 0 ≤ s) (hT : 0 < T) :
    upper P (P.op s f - f) T ≤ 2 * ‖f‖ * s / T := by
  obtain ⟨x,hx⟩ := average_max P (P.op s f - f) T
  let g := fun t => P.op t f x
  have hi (u v : ℝ) : IntervalIntegrable g volume u v := (op_cont P f x).intervalIntegrable _ _
  have he : (∫ u in (0:ℝ)..T, P.op u (P.op s f - f) x) =
      (∫ u in T..T+s, g u) - ∫ u in (0:ℝ)..s, g u := by
    have h₁ : (∫ u in (0:ℝ)..T, P.op u (P.op s f - f) x) =
        ∫ u in (0:ℝ)..T, (g (u+s) - g u) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT.le]
      intro u hu
      change P.op u (P.op s f - f) x = g (u+s) - g u
      rw [map_sub, P.compose u s hu.1 hs]
      rfl
    have hc : Continuous (fun u => g (u+s)) := (op_cont P f x).comp
      (continuous_id.add continuous_const)
    rw [h₁, intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hi _ _),
      intervalIntegral.integral_comp_add_right g, zero_add]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (T+s)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+s))]
  rw [← hx, average_apply, he, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hT.le
  have h₁ : |∫ u in T..T+s, g u| ≤ ‖f‖ * s := chunk P hs hT.le f x
  have h₂ : |∫ u in (0:ℝ)..s, g u| ≤ ‖f‖ * s := by
    simpa [g] using chunk P hs le_rfl f x
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

lemma occupation (P : Flow) (hT : 0 < T) (x : I) :
    ∃ μ : Law, ∀ f : Test, mean μ f = average P f T x := by
  let Λ : PositiveLinearMap ℝ (CompactlySupportedContinuousMap I ℝ) ℝ := {
    toFun := fun f => average P f.toContinuousMap T x
    map_add' := fun f g => congrArg (fun h : Test => h x)
      (average_add P f.toContinuousMap g.toContinuousMap T)
    map_smul' := fun c f => congrArg (fun h : Test => h x)
      (average_smul P c f.toContinuousMap T)
    monotone' := fun f g h => average_mono P hT
      (show f.toContinuousMap ≤ g.toContinuousMap from h) x
  }
  let m := RealRMK.rieszMeasure Λ
  have he (f : Test) : (∫ y, f y ∂m) = average P f T x :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hp : IsProbabilityMeasure m := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h := he 1
    rw [average_one P hT] at h
    simpa [Measure.real_def] using h
  exact ⟨⟨m,hp⟩, he⟩

lemma limit_stationary {α : Type} {l : Filter α} [l.NeBot] {u : α → Law} {R : α → ℝ}
    (hu : Tendsto u l (𝓝 μ)) (ht : Tendsto R l atTop)
    (hh : ∀ᶠ i in l, ∀ f : Test, mean (u i) f ≤ upper P f (R i)) : stationary P μ := by
  intro s hs f
  have h (g : Test) : mean μ (P.op s g) ≤ mean μ g := by
    have hc := (mean_cont (P.op s g - g)).continuousAt.tendsto.comp hu
    have h₀ : Tendsto (fun i => 2 * ‖g‖ * s / R i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have hi : mean μ (P.op s g - g) ≤ 0 := by
      refine le_of_tendsto_of_tendsto hc h₀ ?_
      filter_upwards [hh, ht.eventually (eventually_gt_atTop 0)] with i hi ht'
      exact (hi _).trans (shift P g hs ht')
    rw [← expect_apply, map_sub] at hi
    exact sub_nonpos.mp hi
  have h' := h (-f)
  rw [map_neg, ← expect_apply, ← expect_apply, map_neg, map_neg, neg_le_neg_iff] at h'
  exact le_antisymm (h f) h'

lemma characterized (P : Flow) (μ : Law) : stationary P μ ↔
    ∀ f : Test, ∀ T : ℝ, 0 < T → mean μ f ≤ upper P f T := by
  refine ⟨fun h f _ hT => mean_le_upper h f hT, fun h => ?_⟩
  exact limit_stationary (u := fun _ : ℝ => μ) tendsto_const_nhds tendsto_id
    ((eventually_gt_atTop 0).mono fun _ hT f => h f _ hT)

lemma end_stationary (P : Flow) (h : atEnds μ) : stationary P μ := by
  obtain ⟨p, _, hp⟩ := h
  intro t ht f
  rw [hp, hp, mix, mix, (P.absorbing t ht f).1, (P.absorbing t ht f).2]

lemma end_exists (P : Flow) : {μ : Law | stationary P μ}.Nonempty := by
  let μ : Law := ⟨Measure.dirac (0:I), inferInstance⟩
  refine ⟨μ, end_stationary P ⟨0, ⟨le_rfl,zero_le_one⟩, fun f => ?_⟩⟩
  simp [mean, μ, mix]

lemma occupation_at_max (P : Flow) (f : Test) (hT : 0 < T) :
    ∃ μ : Law, mean μ f = upper P f T ∧ ∀ g : Test, mean μ g ≤ upper P g T := by
  obtain ⟨x,hx⟩ := average_max P f T
  obtain ⟨μ,hμ⟩ := occupation P hT x
  exact ⟨μ, (hμ f).trans hx, fun g => (hμ g).le.trans (average_le P g T x)⟩

lemma optimal_limit (P : Flow) (f : Test) : ∃ μ : Law, stationary P μ ∧
    (∀ ν : Law, stationary P ν → mean ν f ≤ mean μ f) ∧
    Tendsto (upper P f) atTop (𝓝 (mean μ f)) := by
  obtain ⟨μ,hμ,hmax⟩ := (invariant_closed P).isCompact.exists_isMaxOn (end_exists P)
    (mean_cont f).continuousOn
  refine ⟨μ,hμ,fun ν hν => hmax (show ν ∈ {m | stationary P m} from hν), ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact ha.trans_le (mean_le_upper hμ f hT)
  intro b hb
  by_contra h
  have hf : ∃ᶠ T in atTop, 0 < T ∧ b ≤ upper P f T := by
    intro h'
    apply h
    filter_upwards [h', eventually_gt_atTop (0:ℝ)] with T he ht
    exact not_le.mp fun h₀ => he ⟨ht,h₀⟩
  obtain ⟨R,hr,hh⟩ := exists_seq_forall_of_frequently hf
  choose u hu hv using fun n => occupation_at_max P f (hh n).1
  obtain ⟨ν,_,φ,hφ,hν⟩ := isCompact_univ.tendsto_subseq (x := u) (fun n => mem_univ _)
  have hst := limit_stationary (P := P) hν (hr.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun n => hv (φ n))
  have hle : b ≤ mean ν f :=
    ge_of_tendsto ((mean_cont f).continuousAt.tendsto.comp hν)
      (Eventually.of_forall fun n => (hh (φ n)).2.trans (hu (φ n)).ge)
  exact hb.not_ge (hle.trans (hmax (show ν ∈ {m | stationary P m} from hst)))

def chord (f : Test) : Test := f 0 • ((1:Test) - coord) + f 1 • coord

lemma chord_apply (f : Test) (x : I) : chord f x = mix (coord x) f := by
  simp [chord, mix, mul_comm]

lemma op_chord (P : Flow) (ht : 0 ≤ t) (x : I) (f : Test) :
    P.op t (chord f) x = mix (P.op t coord x) f := by
  simp only [chord, map_add, map_smul, map_sub, P.unital t ht]
  simp [mix, mul_comm]

lemma mean_chord (μ : Law) (f : Test) : mean μ (chord f) = mix (mean μ coord) f := by
  have hh : expect μ 1 = 1 := by simp [expect_apply, mean]
  rw [← expect_apply, chord, map_add, map_smul, map_smul, map_sub, hh]
  simp [expect_apply, mix, mul_comm]

lemma mean_range (μ : Law) : mean μ coord ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (coord_bounds x).1), ?_⟩
  have h := mean_mono μ (show coord ≤ (1:Test) from fun x => (coord_bounds x).2)
  simpa [mean] using h

lemma ends_iff (μ : Law) : atEnds μ ↔ mean μ spread = 0 := by
  constructor
  · rintro ⟨p,_,hp⟩
    rw [hp, mix, (spread_zero 0).mpr (Or.inl rfl), (spread_zero 1).mpr (Or.inr rfl)]
    ring
  intro he
  have h := (integral_eq_zero_iff_of_nonneg spread_nonneg (test_integrable μ spread)).mp he
  refine ⟨mean μ coord, mean_range μ, fun f => ?_⟩
  rw [← mean_chord]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rcases (spread_zero x).mp hx with rfl | rfl <;> simp [chord_apply, mix, coord]

lemma boundary (P : Flow) :
    (∀ μ : Law, stationary P μ → atEnds μ) ↔ Tendsto (upper P spread) atTop (𝓝 0) := by
  obtain ⟨μ,hs,hmax,ht⟩ := optimal_limit P spread
  constructor
  · intro h
    rwa [(ends_iff μ).mp (h μ hs)] at ht
  intro h ν hν
  apply (ends_iff ν).mpr
  have he := tendsto_nhds_unique ht h
  exact le_antisymm ((hmax ν hν).trans he.le) (integral_nonneg spread_nonneg)

lemma envelope {d g : Test} (hd : ∀ z, 0 ≤ d z)
    (hp : ∀ z, 0 < g z → 0 < d z) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, g z ≤ ε + C * d z := by
  let S := {z : I | ε ≤ g z}
  have hS : IsCompact S := (isClosed_le continuous_const g.continuous).isCompact
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, fun z => ?_⟩
    have he : ¬ε ≤ g z := fun hz => notMem_empty z (h ▸ (show z ∈ S from hz))
    linarith
  obtain ⟨w,hw,hm⟩ := hS.exists_isMinOn h d.continuous.continuousOn
  have hw' := hp w (hε.trans_le hw)
  refine ⟨‖g‖ / d w, by positivity, fun z => ?_⟩
  by_cases hz : ε ≤ g z
  · have hh := mul_le_mul_of_nonneg_left (hm (show z ∈ S from hz))
      (by positivity : 0 ≤ ‖g‖ / d w)
    rw [div_mul_cancel₀ _ hw'.ne'] at hh
    exact ((le_abs_self _).trans (g.norm_coe_le_norm z)).trans
      (hh.trans (le_add_of_nonneg_left hε.le))
  exact (not_le.mp hz).le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hd z)))

lemma spread_drop (hm : moments P b a) (x : I) (hs : 0 ≤ s) (ht : s ≤ t) :
    P.op s spread x - P.op t spread x = ∫ u in s..t, P.op u (loss b a) x := by
  have hc := op_cont P (loss b a) x
  rw [(hm x s hs).2, (hm x t (hs.trans ht)).2,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s t)]
  ring

lemma mean_change (hm : moments P b a) (x : I) (hs : 0 ≤ s) (ht : s ≤ t) :
    P.op t coord x - P.op s coord x = ∫ u in s..t, P.op u b x := by
  have hc := op_cont P b x
  rw [(hm x s hs).1, (hm x t (hs.trans ht)).1,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s t)]
  ring

lemma stationary_ends (hm : moments P b a) (hd : ∀ z, 0 ≤ loss b a z)
    (hp : ∀ z, 0 < spread z → 0 < loss b a z) (hs : stationary P μ) : atEnds μ := by
  have he : P.op 1 spread = spread - average P (loss b a) 1 := by
    ext x
    rw [(hm x 1 zero_le_one).2]
    change _ = spread x - average P (loss b a) 1 x
    rw [average_apply, inv_one, one_mul]
  have h := hs 1 zero_le_one spread
  rw [he, ← expect_apply, map_sub, expect_apply, expect_apply,
    mean_average hs _ zero_lt_one] at h
  have hz : mean μ (loss b a) = 0 := by linarith
  have hi := (integral_eq_zero_iff_of_nonneg hd (test_integrable μ _)).mp hz
  apply (ends_iff μ).mpr
  apply (integral_eq_zero_iff_of_nonneg spread_nonneg (test_integrable μ _)).mpr
  filter_upwards [hi] with z h₀
  exact le_antisymm (not_lt.mp fun h => (hp z h).ne' h₀) (spread_nonneg z)

lemma decreasing (hm : moments P b a) (hd : ∀ z, 0 ≤ loss b a z)
    (x : I) (hs : 0 ≤ s) (ht : s ≤ t) : P.op t spread x ≤ P.op s spread x := by
  apply sub_nonneg.mp
  rw [spread_drop hm x hs ht]
  exact intervalIntegral.integral_nonneg ht (fun u hu => op_pos P (hs.trans hu.1) hd x)

lemma drift_bound (hm : moments P b a) (hb : ∀ z, |b z| ≤ K * loss b a z)
    (x : I) (hs : 0 ≤ s) (ht : s ≤ t) :
    |P.op t coord x - P.op s coord x| ≤ K * (P.op s spread x - P.op t spread x) := by
  rw [mean_change hm x hs ht, spread_drop hm x hs ht, ← intervalIntegral.integral_const_mul]
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  have hd := op_cont P (loss b a) x
  apply intervalIntegral.integral_mono_on ht ((op_cont P b x).norm.intervalIntegrable _ _)
    ((continuous_const.mul hd).intervalIntegrable _ _)
  intro u hu
  have h := op_abs (f := b) (g := K • loss b a) P (hs.trans hu.1) hb x
  rw [map_smul] at h
  exact h

lemma transport (P : Flow) {d g : Test} (h : ∀ z, g z ≤ ε + C*d z)
    (x : I) (ht : 0 ≤ t) : P.op t g x ≤ ε + C*P.op t d x := by
  have hu : g ≤ ε • (1:Test) + C • d := by
    intro z
    simpa using h z
  have hh := P.positive _ ht hu x
  rw [map_add, op_const P ht, map_smul] at hh
  simpa using hh

lemma rate (hm : moments P b a) (hd : ∀ z, 0 ≤ loss b a z)
    (x : I) (hC : 0 ≤ C) (h : ∀ z, spread z ≤ ε + C * loss b a z) (hT : 0 < T) :
    P.op T spread x ≤ ε + C * spread x / T := by
  have hc := op_cont P (loss b a) x
  have hi : (∫ _u in (0:ℝ)..T, (P.op T spread x - ε)) ≤
      ∫ u in (0:ℝ)..T, C * P.op u (loss b a) x := by
    apply intervalIntegral.integral_mono_on hT.le (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro u hu
    exact sub_le_iff_le_add'.mpr ((decreasing hm hd x hu.1 hu.2).trans (transport P h x hu.1))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    ← spread_drop hm x le_rfl hT.le, P.initial] at hi
  rw [← sub_le_iff_le_add', le_div_iff₀ hT]
  rw [mul_comm]
  exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (op_pos P hT.le spread_nonneg x)) hC)

lemma vanishing (hm : moments P b a) (hd : ∀ z, 0 ≤ loss b a z)
    (hp : ∀ z, 0 < spread z → 0 < loss b a z) (x : I) :
    Tendsto (fun T => P.op T spread x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,h⟩ := envelope hd hp (half_pos hε)
  have hz : Tendsto (fun T : ℝ => C * spread x / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ), hz.eventually (gt_mem_nhds (half_pos hε))]
    with T hT h₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (op_pos P hT.le spread_nonneg x)]
  apply (rate hm hd x hC h hT).trans_lt
  linarith

lemma weight (hK : 0 ≤ K) (hm : moments P b a) (hb : ∀ z, |b z| ≤ K * loss b a z)
    (hv : Tendsto (fun T => P.op T spread x) atTop (𝓝 0)) :
    ∃ p : ℝ, p ∈ Icc (0:ℝ) 1 ∧ Tendsto (fun T => P.op T coord x) atTop (𝓝 p) ∧
      ∀ T, 0 ≤ T → |P.op T coord x - p| ≤ K * P.op T spread x := by
  let A := (fun T => P.op T coord x + K * P.op T spread x) '' Ici (0:ℝ)
  have hn : A.Nonempty := ⟨_,0,self_mem_Ici,rfl⟩
  have hl : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨T,hT,rfl⟩
    exact add_nonneg (op_range P hT x).1 (mul_nonneg hK (op_pos P hT spread_nonneg x))
  let p := sInf A
  have he (T : ℝ) (hT : 0 ≤ T) : |P.op T coord x - p| ≤ K * P.op T spread x := by
    apply abs_le.mpr
    have hu : p ≤ P.op T coord x + K * P.op T spread x :=
      csInf_le hl ⟨T,hT,rfl⟩
    have hi : P.op T coord x - K * P.op T spread x ≤ p := by
      apply le_csInf hn
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total T s with h | h
      · have h₁ := (abs_le.mp (drift_bound hm hb x hT h)).1
        linarith [mul_nonneg hK (op_pos P hs spread_nonneg x)]
      have h₁ := (abs_le.mp (drift_bound hm hb x hs h)).2
      linarith [mul_nonneg hK (op_pos P hT spread_nonneg x)]
    constructor <;> linarith
  have ht : Tendsto (fun T => P.op T coord x) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun T hT => he T hT)
    simpa using hv.const_mul K
  exact ⟨p,isClosed_Icc.mem_of_tendsto ht
    ((eventually_ge_atTop 0).mono fun _ h => op_range P h x), ht, he⟩

lemma interpolation_bound (P : Flow) (x : I) (ht : 0 ≤ t) (f : Test)
    (h : ∀ z, |f z - chord f z| ≤ ε + C*spread z) :
    |P.op t f x - mix (P.op t coord x) f| ≤ ε + C * P.op t spread x := by
  let g : Test := ε • (1:Test) + C • spread
  have hi : ∀ z, |(f - chord f) z| ≤ g z := fun z => by simpa [g] using h z
  have hh := op_abs P ht hi x
  rw [map_sub, ContinuousMap.sub_apply, op_chord P ht] at hh
  exact hh.trans (transport P (d := spread) (C := C) (ε := ε) (g := g)
    (fun z => by simp [g]) x ht)

lemma weak_limit (P : Flow) (f : Test)
    (hv : Tendsto (fun T => P.op T spread x) atTop (𝓝 0))
    (hp : Tendsto (fun T => P.op T coord x) atTop (𝓝 p)) :
    Tendsto (fun T => P.op T f x) atTop (𝓝 (mix p f)) := by
  let g : Test := ⟨fun z => |f z - chord f z|, by fun_prop⟩
  have hg : ∀ z, 0 < g z → 0 < spread z := by
    intro z h
    apply lt_of_le_of_ne (spread_nonneg z)
    intro h₀
    rcases (spread_zero z).mp h₀.symm with rfl | rfl <;> simp [g, chord_apply, mix, coord] at h
  have he : Tendsto (fun T => P.op T f x - mix (P.op T coord x) f) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, _, h⟩ := envelope spread_nonneg hg (half_pos hε)
    have hz : Tendsto (fun T => C * P.op T spread x) atTop (𝓝 0) :=
      by simpa using hv.const_mul C
    filter_upwards [eventually_ge_atTop (0:ℝ), hz.eventually (gt_mem_nhds (half_pos hε))]
      with T hT h₀
    rw [Real.dist_eq, sub_zero]
    exact (interpolation_bound P x hT f h).trans_lt (by linarith)
  have hc : Continuous (fun u => mix u f) := by unfold mix; fun_prop
  have hs := he.add (hc.continuousAt.tendsto.comp hp)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hs

lemma chord_lip (f : Test)
    (h : ∀ z w, |f z - f w| ≤ L * |coord z - coord w|) (z : I) :
    |f z - chord f z| ≤ 2*L*spread z := by
  obtain ⟨h₀,h₁⟩ := coord_bounds z
  have hc : 0 ≤ 1 - coord z := sub_nonneg.mpr h₁
  have hl := h z 0
  have hr := h z 1
  rw [show coord 0 = 0 by rfl, sub_zero, abs_of_nonneg h₀] at hl
  rw [show coord 1 = 1 by rfl, abs_sub_comm (coord z), abs_of_nonneg hc] at hr
  rw [chord_apply, mix, spread_formula,
    show f z - ((1-coord z)*f 0 + coord z*f 1) =
      (1-coord z)*(f z - f 0) + coord z*(f z - f 1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg h₀]
  apply (add_le_add (mul_le_mul_of_nonneg_left hl hc) (mul_le_mul_of_nonneg_left hr h₀)).trans
  exact le_of_eq (by ring)

lemma lip_error (P : Flow) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : |P.op t coord x - p| ≤ K * P.op t spread x)
    (f : Test) (_hL : 0 ≤ L)
    (h : ∀ z w, |f z - f w| ≤ L * |coord z - coord w|) :
    |P.op t f x - mix p f| ≤ (2+K)*L*P.op t spread x := by
  have h₁ := interpolation_bound P x ht f (C := 2*L) (ε := 0) (fun z => by
    simpa using chord_lip f h z)
  have h₂ : |mix (P.op t coord x) f - mix p f| ≤ (K * P.op t spread x)*L := by
    rw [show mix (P.op t coord x) f - mix p f =
      (P.op t coord x - p)*(f 1-f 0) by unfold mix; ring, abs_mul]
    have he : |f 1-f 0| ≤ L := by simpa [coord] using h 1 0
    exact mul_le_mul hw he (abs_nonneg _) (mul_nonneg hK (op_pos P ht spread_nonneg x))
  apply (abs_sub_le _ (mix (P.op t coord x) f) _).trans
  linarith


end EndLaws
end

open EndLaws

theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro P
  refine ⟨optimal_limit P, characterized P, fun _ => end_stationary P, boundary P, ?_⟩
  intro b a K hK hm hb hd hp
  refine ⟨fun _ => stationary_ends hm hd hp, ?_⟩
  intro x
  have hv := vanishing hm hd hp x
  obtain ⟨p,hi,ht,he⟩ := weight hK hm hb hv
  refine ⟨p,hi,fun f => weak_limit P f hv ht, fun T hT => ?_⟩
  exact ⟨he T hT, fun _ _ hC h => rate hm hd x hC h,
    fun f _ hL => lip_error P hT hK (he T hT) f hL⟩

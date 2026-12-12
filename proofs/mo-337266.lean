import OMAStatements.S_mo_337266

/-!
A stochastic retraction fixes the tangent to the outgoing two-point arc.
Its differential is linear, so it must also realize the opposite tangent.
A separating linear functional rules that out unless the tangent vanishes.
Averaging with fixed laws then propagates zero velocity along the arc,
contrary to the fact that the statistic distinguishes all its points.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_337266

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {c : ℝ → E} {v : E}

lemma RightTangent.scalar (h : RightTangent c v) (f : E →L[ℝ] ℝ) :
    Tendsto (fun t : ℝ => (f (c t) - f (c 0)) / t) (𝓝[>] 0) (𝓝 (f v)) := by
  unfold RightTangent at h
  simpa only [Function.comp_def, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]
    using (f.continuous.tendsto v).comp h

lemma RightTangent.congr {d : ℝ → E} (h : RightTangent c v) (h0 : c 0 = d 0)
    (hd : c =ᶠ[𝓝[>] 0] d) : RightTangent d v := by
  unfold RightTangent at *
  apply h.congr'
  filter_upwards [hd] with t ht
  rw [ht, h0]

lemma line_tangent (v : E) : RightTangent (fun t => t • v) v := by
  unfold RightTangent
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_smul, sub_zero, inv_smul_smul₀ ht.ne']

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]

lemma velocity_zero (hc : c 0 = 0) (hv : RightTangent c v)
    (p : E → ℝ) (hp : ContinuousAt p 0) (hn : ∀ x, 0 ≤ p x)
    {ε : ℝ} (he : 0 < ε) (hi : ∀ t ∈ Icc 0 ε, p (c t) = t)
    (hR : FirstOrder (c ∘ p)) : v = 0 := by
  obtain ⟨L, hL⟩ := hR
  have hp0 : p 0 = 0 := by rw [← hc, hi 0 (left_mem_Icc.mpr he.le)]
  have hfix : L v = v := by
    have h : RightTangent c (L v) := by
      apply (hL c v hc hv).congr
      · simp [hc, hp0]
      · filter_upwards [Ioc_mem_nhdsGT he] with t ht
        simp [hi t ⟨ht.1.le, ht.2⟩]
    exact tendsto_nhds_unique h hv
  by_contra hne
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  have hpos : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ f (c t) := by
    have h := hv.scalar f
    rw [hf] at h
    obtain ⟨s, hs, mem⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with t hts (ht : 0 ≤ t)
    rcases ht.eq_or_lt with rfl | htp
    · simp [hc]
    have ht' : 0 < (f (c t) - f (c 0)) / t := mem ⟨hts, htp⟩
    rw [hc, map_zero, sub_zero] at ht'
    exact ((div_pos_iff_of_pos_right htp).mp ht').le
  have hlim : Tendsto (fun t : ℝ => p (t • (-v))) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => hn _⟩
    have hs : Tendsto (fun t : ℝ => t • (-v)) (𝓝[>] 0) (𝓝 0) := by
      have hl : Continuous (fun t : ℝ => t • (-v)) := continuous_id.smul continuous_const
      simpa only [zero_smul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hl.tendsto 0)
    simpa [hp0, Function.comp_def] using hp.tendsto.comp hs
  have hneg := (hL _ _ (zero_smul ℝ (-v)) (line_tangent (-v))).scalar f
  rw [map_neg, hfix, map_neg, hf] at hneg
  obtain ⟨t, ht, ht', ht0⟩ := ((hlim.eventually hpos).and
    ((hneg.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  simp only [Function.comp_apply, zero_smul, hp0, hc, map_zero, sub_zero] at ht'
  exact (not_lt_of_ge (div_nonneg ht (le_of_lt ht0))) ht'

end

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    {c : ℝ → E} {ε : ℝ}

lemma translate_constant (he : 0 < ε) (hc : ContinuousOn c (Icc 0 ε))
    (h : ∀ s ∈ Icc 0 ε, RightTangent (fun t => c ((t+s)/2)) 0) :
    c (ε/2) = c 0 := by
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  let g (x : ℝ) := f (c x)
  have cont : ContinuousOn g (Icc 0 (ε/2)) :=
    f.continuous.comp_continuousOn (hc.mono (Icc_subset_Icc_right (by linarith)))
  have hd (x) (hx : x ∈ Ico 0 (ε/2)) : HasDerivWithinAt g 0 (Ici x) x := by
    have hx' : 2*x ∈ Icc 0 ε := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs := (h _ hx').scalar f
    have scale : Tendsto (fun y => 2*(y-x)) (𝓝[>] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun y : ℝ => 2*(y-x)) := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi x) (hcont.tendsto x)
      · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        exact mul_pos (by norm_num) (sub_pos.mpr hy)
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Ici x \ {x} = Ioi x by ext y; simp]
    have lim := (hs.comp scale).const_mul 2
    rw [map_zero, mul_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp only [Function.comp_def, slope_def_field, g, show (2*(y-x)+2*x)/2 = y by ring,
      show (0+2*x)/2 = x by ring]
    field_simp
  rw [map_sub]
  exact sub_eq_zero.mpr (constant_of_has_deriv_right_zero cont hd _ (right_mem_Icc.mpr (by positivity)))

end

section

variable {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]

lemma statistic_arc {a b : H} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Icc 0 1) :
    statistic a b (arc a b t) = t := by
  let f := fun y => min 1 (dist y a / dist a b)
  have hi (x : H) : Integrable f (Measure.dirac x) :=
    integrable_dirac (by finiteness)
  unfold statistic arc
  rw [integral_add_measure ((hi a).smul_measure ENNReal.ofReal_ne_top)
    ((hi b).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal ht.1]
  simp [f, dist_comm b a, div_self (dist_ne_zero.mpr hab)]

omit [BorelSpace H] in
lemma statistic_nonneg (a b : H) (μ : Measure H) : 0 ≤ statistic a b μ :=
  integral_nonneg (fun _ => le_min zero_le_one (div_nonneg dist_nonneg dist_nonneg))

end

lemma half_arc {H : Type*} [MeasurableSpace H] (a b : H) {t s : ℝ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    half (arc a b t) (arc a b s) = arc a b ((t+s)/2) := by
  unfold half arc
  rw [add_add_add_comm, ← add_smul, ← add_smul, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
    ← ENNReal.ofReal_add ht.1 hs.1, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  ring_nf

end OMA.S_mo_337266

open OMA.S_mo_337266

theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  rintro H E _ _ _ _ _ _ _ _ _ _ _ _ _ a b hab
    ⟨chart, inv, ε, he, he1, _, hc, hinv, hcont, ⟨v, hv⟩, hp, hr, hhalf⟩
  let c := chart ∘ arc a b
  let p := statistic a b ∘ inv
  have hi (t) (ht : t ∈ Icc 0 ε) : p (c t) = t := by
    simp only [p, c, Function.comp_apply, hinv _ ht]
    exact statistic_arc hab (Icc_subset_Icc_right he1 ht)
  have hz := velocity_zero (c := c) hc hv p hp (fun _ => statistic_nonneg _ _ _) he hi hr
  subst v
  have hm (s) (hs : s ∈ Icc 0 ε) : RightTangent (fun t => c ((t+s)/2)) 0 := by
    obtain ⟨L, hL⟩ := hhalf s hs
    have h := hL c 0 hc hv
    rw [map_zero] at h
    have hstep (t) (ht : t ∈ Icc 0 ε) : chart (half (inv (c t)) (arc a b s)) = c ((t+s)/2) := by
      simp only [c, Function.comp_apply, hinv _ ht]
      rw [half_arc a b (Icc_subset_Icc_right he1 ht) (Icc_subset_Icc_right he1 hs)]
    refine h.congr (d := fun t => c ((t+s)/2)) (hstep 0 (left_mem_Icc.mpr he.le)) ?_
    filter_upwards [Ioc_mem_nhdsGT he] with t ht
    exact hstep t ⟨ht.1.le, ht.2⟩
  have eq := congrArg p (translate_constant he hcont hm)
  change p (c _) = p (c _) at eq
  rw [hi _ ⟨by positivity, by linarith⟩, hi _ (left_mem_Icc.mpr he.le)] at eq
  linarith

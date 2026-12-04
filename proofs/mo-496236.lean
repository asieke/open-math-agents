import OMAStatements.S_mo_496236

namespace OMA.S_mo_496236

open Set Filter Topology ENNReal
open scoped NNReal

private abbrev usualMetric : MetricSpace ℝ := inferInstance
private abbrev realTopology : TopologicalSpace ℝ := inferInstance

private def cube (x : ℝ) : ℝ := x ^ 3

private lemma cube_strictMono : StrictMono cube :=
  Odd.strictMono_pow (by decide : Odd (3 : ℕ))

private lemma cube_continuous : Continuous cube := continuous_id.pow 3

private lemma cube_surjective : Function.Surjective cube := by
  apply cube_continuous.surjective
  · exact tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)
  · have h : Tendsto (fun x : ℝ => -cube (-x)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop)
    convert h using 1
    ext x
    unfold cube
    ring

private noncomputable def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  (cube_strictMono.orderIsoOfSurjective cube cube_surjective).toHomeomorph

private noncomputable abbrev cubeMetric : MetricSpace ℝ :=
  MetricSpace.induced cube cube_strictMono.injective usualMetric

private lemma cubeMetric_compatible : CompatComplete realTopology cubeMetric := by
  constructor
  · exact cubeHomeomorph.isInducing.eq_induced.symm
  · refine (@IsUniformInducing.completeSpace_congr ℝ ℝ
      cubeMetric.toPseudoMetricSpace.toUniformSpace (inferInstance : UniformSpace ℝ)
      cube ?_ cube_surjective).mpr inferInstance
    exact @IsUniformInducing.mk ℝ ℝ cubeMetric.toPseudoMetricSpace.toUniformSpace
      (inferInstance : UniformSpace ℝ) cube rfl

private noncomputable def lengthVia (f γ : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (f ∘ γ) (Icc a b)

private lemma variation_add (f : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) =
      eVariationOn f (Icc a c) := by
  simpa using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)

private lemma variation_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hbv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (fun y => eVariationOn f (Icc a y)) (Icc a b) := by
  let V := fun y => eVariationOn f (Icc a y)
  have hfin (y : ℝ) (hy : y ∈ Icc a b) : V y ≠ ⊤ :=
    hbv.mono (Icc_subset_Icc le_rfl hy.2)
  suffices hc : ContinuousOn (fun y => (V y).toReal) (Icc a b) by
    apply (continuous_ofReal.comp_continuousOn hc).congr
    intro y hy
    exact (ofReal_toReal (hfin y hy)).symm
  intro x hx
  change Tendsto (fun y => (V y).toReal) (𝓝[Icc a b] x) (𝓝 (V x).toReal)
  let left := fun y => eVariationOn f (Icc a b ∩ Icc y x)
  let right := fun y => eVariationOn f (Icc a b ∩ Icc x y)
  have hl : Tendsto (fun y => (left y).toReal) (𝓝[Icc a b] x) (𝓝 0) := by
    simpa only [Function.comp_def, left, toReal_zero] using
      (tendsto_toReal zero_ne_top).comp
        (hbv.tendsto_eVariationOn_Icc_zero_left (hf x hx |>.mono inter_subset_left))
  have hr : Tendsto (fun y => (right y).toReal) (𝓝[Icc a b] x) (𝓝 0) := by
    simpa only [Function.comp_def, right, toReal_zero] using
      (tendsto_toReal zero_ne_top).comp
        (hbv.tendsto_eVariationOn_Icc_zero_right x (hf x hx |>.mono inter_subset_left))
  have he : Tendsto (fun y => (left y).toReal + (right y).toReal) (𝓝[Icc a b] x) (𝓝 0) := by
    simpa only [add_zero] using hl.add hr
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [self_mem_nhdsWithin] with y hy
  rcases le_total y x with h | h
  · have hset : Icc a b ∩ Icc y x = Icc y x :=
      inter_eq_right.mpr (Icc_subset_Icc hy.1 hx.2)
    have hstep : V y + left y = V x := by
      simpa only [left, hset] using variation_add f hy.1 h
    have heq := congrArg ENNReal.toReal hstep
    rw [toReal_add (hfin y hy) (hbv.mono inter_subset_left)] at heq
    rw [Real.dist_eq, abs_of_nonpos (by linarith [toReal_nonneg (a := left y)])]
    linarith [toReal_nonneg (a := right y)]
  · have hset : Icc a b ∩ Icc x y = Icc x y :=
      inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)
    have hstep : V x + right y = V y := by
      simpa only [right, hset] using variation_add f hx.1 h
    have heq := congrArg ENNReal.toReal hstep
    rw [toReal_add (hfin x hx) (hbv.mono inter_subset_left)] at heq
    rw [Real.dist_eq, abs_of_nonneg (by linarith [toReal_nonneg (a := right y)])]
    linarith [toReal_nonneg (a := left y)]

private lemma cube_boundedVariation {γ : ℝ → ℝ} {a b : ℝ}
    (hγ : Rect realTopology usualMetric γ a b) :
    BoundedVariationOn (cube ∘ γ) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.2.1
  let R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  let K : ℝ≥0 := ⟨3 * R ^ 2, by positivity⟩
  have hLip : LipschitzOnWith K cube (Icc (-R) R) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => 3 * x ^ 2)
    · intro x hx
      exact ((hasDerivAt_id x).pow 3 |>.congr_deriv (by dsimp [id]; ring)).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe]
      change ‖3 * x ^ 2‖ ≤ 3 * R ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hx' := abs_le.mpr hx
      calc
        3 * x ^ 2 = 3 * |x| ^ 2 := by rw [sq_abs]
        _ ≤ 3 * R ^ 2 := by gcongr
  refine hLip.comp_boundedVariationOn ?_ hγ.2.2
  intro x hx
  exact abs_le.mp ((by simpa [Real.norm_eq_abs] using hC x hx : |γ x| ≤ C).trans (le_max_left _ _))

private lemma cube_lengthStructure : IsLengthStructure realTopology usualMetric (lengthVia cube) where
  congr γ γ' a b h := eVariationOn.congr (h.comp_left (g := cube))
  additive γ a b c _ hc := (variation_add (cube ∘ γ) hc.1 hc.2).symm
  cont γ a b h :=
    variation_continuousOn (cube_continuous.comp_continuousOn h.2.1) (cube_boundedVariation h)
  reparam γ a b φ a' b' _ hab' hφ hm := by
    change eVariationOn ((cube ∘ γ) ∘ φ) (Icc a' b') = eVariationOn (cube ∘ γ) (Icc a b)
    rcases hm with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
    · rw [eVariationOn.comp_eq_of_monotoneOn _ _ hm.monotoneOn,
        hφ.image_Icc_of_monotoneOn hab' hm.monotoneOn, ha, hb]
    · rw [eVariationOn.comp_eq_of_antitoneOn _ _ hm.antitoneOn,
        hφ.image_Icc_of_antitoneOn hab' hm.antitoneOn, ha, hb]
  nhds_sep x U hU := by
    have hU' : cube '' U ∈ 𝓝 (cube x) := cubeHomeomorph.isOpenMap.image_mem_nhds hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU'
    refine ⟨ENNReal.ofReal ε, ofReal_pos.mpr hε, ?_⟩
    intro γ a b hγ ha hb
    have hout : cube (γ b) ∉ Metric.ball (cube x) ε := by
      intro h
      obtain ⟨z, hz, he⟩ := hsub h
      exact hb (cube_strictMono.injective he ▸ hz)
    have hle : ε ≤ dist (cube (γ b)) (cube x) := le_of_not_gt hout
    calc
      ENNReal.ofReal ε ≤ edist (cube (γ a)) (cube (γ b)) := by
        rw [edist_comm, edist_dist, ha]
        exact ofReal_le_ofReal hle
      _ ≤ lengthVia cube γ a b :=
        eVariationOn.edist_le (cube ∘ γ) (left_mem_Icc.mpr hγ.1) (right_mem_Icc.mpr hγ.1)

private lemma variation_of_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = edist (f a) (f b) := by
  change eVariationOn (id ∘ f) (Icc a b) = _
  rw [eVariationOn.comp_eq_of_monotoneOn id f hm, hc.image_Icc_of_monotoneOn hab hm,
    eVariationOn_id_Icc, edist_dist, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab))]

private lemma variation_of_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = edist (f a) (f b) := by
  change eVariationOn (id ∘ f) (Icc a b) = _
  rw [eVariationOn.comp_eq_of_antitoneOn id f hm, hc.image_Icc_of_antitoneOn hab hm,
    eVariationOn_id_Icc, edist_dist, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab))]

private lemma distanceVia (f : ℝ → ℝ) (hf : Continuous f) (hm : Monotone f) (x y : ℝ) :
    edist (f x) (f y) = pathDist realTopology usualMetric (lengthVia f) x y := by
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf ?_
    rintro ⟨hγ, ha, hb⟩
    simpa only [lengthVia, Function.comp_apply, ha, hb] using
      (eVariationOn.edist_le (f ∘ γ) (left_mem_Icc.mpr hγ.1) (right_mem_Icc.mpr hγ.1))
  · let γ := fun t : ℝ => x + t * (y - x)
    have ha : γ 0 = x := by simp [γ]
    have hb : γ 1 = y := by simp [γ]
    have hc : Continuous γ := by dsimp [γ]; fun_prop
    have hv (g : ℝ → ℝ) (hg : Continuous g) (hgm : Monotone g) :
        lengthVia g γ 0 1 = edist (g x) (g y) := by
      unfold lengthVia
      rw [← ha, ← hb]
      rcases le_total x y with h | h
      · have hγ : Monotone γ := fun s t hst =>
          add_le_add_right (mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr h)) _
        exact variation_of_monotone zero_le_one (hg.comp hc).continuousOn
          ((hgm.comp hγ).monotoneOn _)
      · have hγ : Antitone γ := fun s t hst =>
          add_le_add_right (mul_le_mul_of_nonpos_right hst (sub_nonpos.mpr h)) _
        exact variation_of_antitone zero_le_one (hg.comp hc).continuousOn
          ((hgm.comp_antitone hγ).antitoneOn _)
    have hrect : Rect realTopology usualMetric γ 0 1 := by
      refine ⟨zero_le_one, hc.continuousOn, ?_⟩
      change lengthVia id γ 0 1 ≠ ⊤
      rw [hv id continuous_id monotone_id]
      exact edist_ne_top _ _
    unfold pathDist
    exact iInf_le_of_le γ (iInf_le_of_le 0 (iInf_le_of_le 1
      (iInf_le_of_le ⟨hrect, ha, hb⟩ (hv f hf hm).le)))

private noncomputable def oscillation (x : ℝ) : ℝ := x * Real.sin x⁻¹

private lemma oscillation_continuous : Continuous oscillation := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => lt_of_le_of_lt ?_ hy⟩
    simp only [oscillation, zero_mul, Real.dist_eq, sub_zero, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · unfold oscillation
    exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_id.inv₀ hx))

private lemma oscillation_cube_lipschitz : LipschitzOnWith 6 (cube ∘ oscillation) (Icc 0 1) := by
  rw [← closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)]
  refine LipschitzOnWith.closure (cube_continuous.comp oscillation_continuous).continuousOn ?_
  let D := fun x : ℝ => 3 * x ^ 2 * (Real.sin x⁻¹) ^ 3 -
    3 * x * (Real.sin x⁻¹) ^ 2 * Real.cos x⁻¹
  apply (convex_Ioc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := D)
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hinv := (hasDerivAt_id x).inv hx0
    have hsin := hinv.sin
    have h := ((hasDerivAt_id x).mul hsin).pow 3
    apply (h.congr_deriv ?_).hasDerivWithinAt
    dsimp [D, id]
    field_simp
    ring
  · intro x hx
    rw [← NNReal.coe_le_coe]
    change ‖D x‖ ≤ 6
    rw [Real.norm_eq_abs]
    have ha : |x| ≤ 1 := by simpa [abs_of_pos hx.1] using hx.2
    have hs := Real.abs_sin_le_one x⁻¹
    have hc := Real.abs_cos_le_one x⁻¹
    calc
      |D x| ≤ |3 * x ^ 2 * (Real.sin x⁻¹) ^ 3| +
          |3 * x * (Real.sin x⁻¹) ^ 2 * Real.cos x⁻¹| := by
        rw [← Real.norm_eq_abs (D x), ← Real.norm_eq_abs (3 * x ^ 2 * (Real.sin x⁻¹) ^ 3),
          ← Real.norm_eq_abs (3 * x * (Real.sin x⁻¹) ^ 2 * Real.cos x⁻¹)]
        exact norm_sub_le
          (3 * x ^ 2 * (Real.sin x⁻¹) ^ 3) (3 * x * (Real.sin x⁻¹) ^ 2 * Real.cos x⁻¹)
      _ = 3 * |x| ^ 2 * |Real.sin x⁻¹| ^ 3 +
          3 * |x| * |Real.sin x⁻¹| ^ 2 * |Real.cos x⁻¹| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ 3 * (1 : ℝ) ^ 2 * 1 ^ 3 + 3 * 1 * 1 ^ 2 * 1 := by gcongr
      _ = 6 := by norm_num

private noncomputable def sample (n : ℕ) : ℝ :=
  (Real.pi / 2 + n * Real.pi)⁻¹

private lemma sample_pos (n : ℕ) : 0 < sample n := by
  unfold sample
  have := Real.pi_pos
  positivity

private lemma sample_antitone : Antitone sample := by
  intro i j hij
  unfold sample
  apply inv_anti₀ (by have := Real.pi_pos; positivity)
  gcongr

private lemma sample_mem (n : ℕ) : sample n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(sample_pos n).le, (sample_antitone (Nat.zero_le n)).trans ?_⟩
  have h := Real.pi_gt_three
  simp only [sample, Nat.cast_zero, zero_mul, add_zero]
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma oscillation_sample (n : ℕ) :
    oscillation (sample n) = sample n * (-1 : ℝ) ^ n := by
  unfold oscillation
  rw [show (sample n)⁻¹ = Real.pi / 2 + n * Real.pi by simp [sample]]
  simp [Real.sin_add_nat_mul_pi]

private lemma sample_gap (n : ℕ) :
    sample n ≤ dist (oscillation (sample (n + 1))) (oscillation (sample n)) := by
  rw [Real.dist_eq, oscillation_sample, oscillation_sample, pow_succ,
    show sample (n + 1) * ((-1 : ℝ) ^ n * -1) - sample n * (-1 : ℝ) ^ n =
      (-1 : ℝ) ^ n * (-(sample (n + 1) + sample n)) by ring]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (add_nonneg (sample_pos (n + 1)).le (sample_pos n).le)]
  linarith [sample_pos (n + 1)]

private lemma oscillation_unboundedVariation :
    ¬ BoundedVariationOn oscillation (Icc 0 1) := by
  intro hb
  let g := oscillation ∘ sample
  have hg : BoundedVariationOn g (univ : Set ℕ) :=
    ne_top_of_le_ne_top hb
      (eVariationOn.comp_le_of_antitoneOn oscillation sample (sample_antitone.antitoneOn _)
        (fun i _ => sample_mem i))
  have hsum : Summable (fun i : ℕ => sample i) := by
    refine summable_of_sum_range_le (fun i => (sample_pos i).le)
      (c := (eVariationOn g univ).toReal) ?_
    intro n
    have H := eVariationOn.sum_le (f := g) (n := n) monotone_id (fun i => mem_univ i)
    refine (Finset.sum_le_sum fun i _ => sample_gap i).trans ?_
    rw [← ofReal_le_iff_le_toReal hg, ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    simpa only [id, edist_dist, g, Function.comp_apply] using H
  have hshift : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
    refine (hsum.mul_left Real.pi).of_nonneg_of_le (fun i => by positivity) ?_
    intro i
    have hp := Real.pi_pos
    have hd : 0 < Real.pi / 2 + (i : ℝ) * Real.pi := by positivity
    unfold sample
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hd]
    nlinarith
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hshift

end OMA.S_mo_496236

open OMA.S_mo_496236 Set

theorem OMA.solution : type_of% @OMA.S_mo_496236.main := by
  let chart := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toHomeomorph
  let hc := chart.isOpenEmbedding
  refine ⟨1, ℝ, realTopology, inferInstance, inferInstance, hc.singletonChartedSpace,
    hc.isManifold_singleton, usualMetric, cubeMetric, lengthVia cube, ?_, ?_,
    cube_lengthStructure, ?_, cubeMetric_compatible, ?_⟩
  · exact ⟨rfl, inferInstance⟩
  · intro x y
    rw [← edist_dist]
    exact distanceVia id continuous_id monotone_id x y
  · intro x y
    change ENNReal.ofReal (dist (cube x) (cube y)) = _
    rw [← edist_dist]
    exact distanceVia cube cube_continuous cube_strictMono.monotone x y
  · refine ⟨oscillation, ⟨zero_le_one, oscillation_continuous.continuousOn, ?_⟩,
      fun h => oscillation_unboundedVariation h.2.2⟩
    change BoundedVariationOn (cube ∘ oscillation) (Icc 0 1)
    exact oscillation_cube_lipschitz.comp_boundedVariationOn (mapsTo_id _)
      (BoundedVariationOn.id_Icc 0 1)

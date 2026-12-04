import OMAStatements.S_mo_126897

namespace OMA.Hedgehog126897

open Set Filter
open scoped Topology

abbrev Radius := Set.Icc (0 : ℝ) 1
abbrev Weight := ℕ → Set.Ioc (0 : ℝ) 1
abbrev Ambient := BoundedContinuousFunction ℕ ℝ

/-- A point has at most one nonzero coordinate. The zero vector is the common hub. -/
def Star := {x : ℕ → ℝ // (∀ n, x n ∈ Icc 0 1) ∧
  ∀ i j, i ≠ j → x i * x j = 0}

def hub : Star :=
  ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => zero_mul _⟩

noncomputable def spine (n : ℕ) (t : Radius) : Star := by
  refine ⟨fun i => if i = n then t.val else 0, ?_, ?_⟩
  · intro i
    change (if i = n then t.val else 0) ∈ Icc 0 1
    split_ifs
    · exact t.property
    · exact ⟨le_rfl, zero_le_one⟩
  · intro i j hij
    by_cases hi : i = n
    · have hj : j ≠ n := fun hj => hij (hi.trans hj.symm)
      simp [hi, hj]
    · simp [hi]

def coord (n : ℕ) (x : Star) : Radius := ⟨x.val n, x.property.1 n⟩

noncomputable def project (n : ℕ) (x : Star) : Star := spine n (coord n x)

lemma exists_coord_ne_zero {x : Star} (hx : x ≠ hub) : ∃ n, x.val n ≠ 0 := by
  by_contra! h
  exact hx (Subtype.ext (funext h))

lemma project_hub_of_zero {n : ℕ} {x : Star} (h : x.val n = 0) :
    project n x = hub := by
  apply Subtype.ext
  funext i
  change (if i = n then x.val n else 0) = 0
  simp [h]

lemma project_self_of_ne_zero {n : ℕ} {x : Star} (h : x.val n ≠ 0) :
    project n x = x := by
  apply Subtype.ext
  funext i
  change (if i = n then x.val n else 0) = x.val i
  split_ifs with hi
  · subst i
    rfl
  · exact ((mul_eq_zero.mp (x.property.2 i n hi)).resolve_right h).symm

lemma project_eq_self_or_hub (n : ℕ) (x : Star) :
    project n x = x ∨ project n x = hub := by
  by_cases h : x.val n = 0
  · exact Or.inr (project_hub_of_zero h)
  · exact Or.inl (project_self_of_ne_zero h)

lemma exists_project_eq (x : Star) : ∃ n, project n x = x := by
  by_cases hx : x = hub
  · subst x
    exact ⟨0, project_hub_of_zero rfl⟩
  · obtain ⟨n, hn⟩ := exists_coord_ne_zero hx
    exact ⟨n, project_self_of_ne_zero hn⟩

lemma hub_mem_range_spine (n : ℕ) : hub ∈ range (spine n) :=
  ⟨coord n hub, project_hub_of_zero rfl⟩

noncomputable def uniformWeight : Weight := fun _ => ⟨1, zero_lt_one, le_rfl⟩

noncomputable def shrinkingWeight : Weight := fun n =>
  ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).2
    (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

noncomputable def embed (w : Weight) (x : Star) : Ambient := by
  have h (n : ℕ) : (w n).val * x.val n ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (w n).property.1.le (x.property.1 n).1,
      mul_le_one₀ (w n).property.2 (x.property.1 n).1 (x.property.1 n).2⟩
  refine BoundedContinuousFunction.mkOfDiscrete (fun n => (w n).val * x.val n) 1 ?_
  intro i j
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [(h i).1, (h j).2], by linarith [(h i).2, (h j).1]⟩

lemma embed_apply (w : Weight) (x : Star) (n : ℕ) :
    embed w x n = (w n).val * x.val n := rfl

lemma embed_injective (w : Weight) : Function.Injective (embed w) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact mul_left_cancel₀ (w n).property.1.ne' (congrArg (fun f : Ambient => f n) h)

noncomputable abbrev metric (w : Weight) : MetricSpace Star :=
  MetricSpace.induced (embed w) (embed_injective w) inferInstance

lemma embed_isometry (w : Weight) :
    letI := metric w
    Isometry (embed w) := by
  let _ := metric w
  exact Isometry.of_dist_eq fun _ _ => rfl

-- The inequalities and pairwise zero products describe a closed image.
lemma range_embed (w : Weight) :
    range (embed w) =
      (⋂ n, {f : Ambient | f n ∈ Icc 0 (w n).val}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {f : Ambient | f i * f j = 0} := by
  ext f
  simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    simp only [embed_apply]
    refine ⟨fun n => ⟨mul_nonneg (w n).property.1.le (x.property.1 n).1, ?_⟩, ?_⟩
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (x.property.1 n).2 (w n).property.1.le
    · intro i j hij
      rcases mul_eq_zero.mp (x.property.2 i j hij) with hi | hj
      · simp [hi]
      · simp [hj]
  · rintro ⟨h, hz⟩
    let x : Star := ⟨fun n => f n / (w n).val,
      fun n => ⟨div_nonneg (h n).1 (w n).property.1.le,
        (div_le_one (w n).property.1).2 (h n).2⟩, by
      intro i j hij
      rcases mul_eq_zero.mp (hz i j hij) with hi | hj
      · simp [hi]
      · simp [hj]⟩
    refine ⟨x, BoundedContinuousFunction.ext fun n => ?_⟩
    change (w n).val * (f n / (w n).val) = f n
    exact mul_div_cancel₀ (f n) (w n).property.1.ne'

lemma complete (w : Weight) :
    letI := metric w
    CompleteSpace Star := by
  let _ := metric w
  apply (completeSpace_iff_isComplete_range (embed_isometry w).isUniformInducing).mpr
  apply IsClosed.isComplete
  rw [range_embed]
  refine IsClosed.inter (isClosed_iInter fun n => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact isClosed_Icc.preimage (BoundedContinuousFunction.lipschitz_eval_const n).continuous
  · exact isClosed_eq
      ((BoundedContinuousFunction.lipschitz_eval_const i).continuous.mul
        (BoundedContinuousFunction.lipschitz_eval_const j).continuous) continuous_const

lemma continuous_val (w : Weight) (n : ℕ) :
    letI := metric w
    Continuous (fun x : Star => x.val n) := by
  let _ := metric w
  have hEval : Continuous (fun f : Ambient => f n) :=
    (BoundedContinuousFunction.lipschitz_eval_const n).continuous
  have h := hEval.comp
    (embed_isometry w).continuous
  have heq (x : Star) : embed w x n / (w n).val = x.val n := by
    rw [embed_apply, mul_div_cancel_left₀ _ (w n).property.1.ne']
  simpa only [Function.comp_apply, heq] using h.div_const (w n).val

lemma continuous_coord (w : Weight) (n : ℕ) :
    letI := metric w
    Continuous (coord n) := by
  let _ := metric w
  exact (continuous_val w n).subtype_mk _

noncomputable def spineLine (w : Weight) (n : ℕ) : ℝ →ₗ[ℝ] Ambient :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    (embed w (spine n ⟨1, zero_le_one, le_rfl⟩))

lemma embed_spine (w : Weight) (n : ℕ) (t : Radius) :
    embed w (spine n t) = spineLine w n t.val := by
  ext i
  simp only [spineLine, LinearMap.smulRight_apply, LinearMap.id_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, embed_apply]
  change (w i).val * (if i = n then t.val else 0) =
    t.val * ((w i).val * (if i = n then 1 else 0))
  split_ifs <;> simp [mul_comm]

lemma continuous_spine (w : Weight) (n : ℕ) :
    letI := metric w
    Continuous (spine n) := by
  let _ := metric w
  apply (embed_isometry w).isEmbedding.isInducing.continuous_iff.mpr
  have heq : embed w ∘ spine n =
      (fun t : Radius => t.val • embed w (spine n ⟨1, zero_le_one, le_rfl⟩)) :=
    funext (embed_spine w n)
  rw [heq]
  exact continuous_subtype_val.smul continuous_const

noncomputable abbrev topology (w : Weight) : TopologicalSpace Star :=
  (metric w).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

lemma continuous_project (w v : Weight) (n : ℕ) :
    Continuous[topology w, topology v] (project n) :=
  @Continuous.comp Star Radius Star (topology w) inferInstance (topology v)
    (coord n) (spine n) (continuous_spine v n) (continuous_coord w n)

lemma eq_iUnion_spine_inter (s : Set Star) :
    s = ⋃ n, range (spine n) ∩ s := by
  ext x
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_project_eq x
    exact ⟨n, ⟨coord n x, hn⟩, hx⟩
  · rintro ⟨_, _, hx⟩
    exact hx

lemma preconnected_of_spine_inter (w : Weight) {s : Set Star} (hh : hub ∈ s)
    (hs : ∀ n, @IsPreconnected Star (topology w) (range (spine n) ∩ s)) :
    @IsPreconnected Star (topology w) s := by
  let _ := metric w
  rw [eq_iUnion_spine_inter s]
  exact isPreconnected_iUnion
    ⟨hub, mem_iInter.mpr fun n => ⟨hub_mem_range_spine n, hh⟩⟩ hs

-- Each spine meets a convex ambient set in the image of a real interval.
lemma preconnected_spine_inter (w : Weight) (n : ℕ) {C : Set Ambient} (hC : Convex ℝ C) :
    @IsPreconnected Star (topology w) (range (spine n) ∩ embed w ⁻¹' C) := by
  let _ := metric w
  have heq : (Subtype.val : Radius → ℝ) ⁻¹' ((spineLine w n) ⁻¹' C) =
      spine n ⁻¹' (embed w ⁻¹' C) := by
    ext t
    simp only [mem_preimage, embed_spine]
  rw [← image_univ, ← image_inter_preimage, univ_inter, ← heq]
  refine IsPreconnected.image ?_ _ (continuous_spine w n).continuousOn
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [Subtype.image_preimage_coe]
  exact ((convex_Icc (𝕜 := ℝ) 0 1).inter
    (hC.affine_preimage (spineLine w n).toAffineMap)).isPreconnected

lemma connected (w : Weight) :
    @ConnectedSpace Star (topology w) := by
  let _ := metric w
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨hub, mem_univ _⟩, preconnected_of_spine_inter w (mem_univ _) fun n => ?_⟩
  simpa only [preimage_univ] using preconnected_spine_inter w n (convex_univ (𝕜 := ℝ))

lemma preconnected_spine_inter_ball (w : Weight) (n : ℕ) (x : Star) (r : ℝ) :
    letI := metric w
    IsPreconnected (range (spine n) ∩ Metric.ball x r) := by
  let _ := metric w
  exact preconnected_spine_inter w n (convex_ball (embed w x) r)

lemma locallyConnected (w : Weight) :
    @LocallyConnectedSpace Star (topology w) := by
  let _ := metric w
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  obtain ⟨r, hr, hU⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  by_cases hx : x = hub
  · subst x
    have hm := Metric.mem_ball_self (x := hub) hr
    exact ⟨_, hU, Metric.isOpen_ball, hm, ⟨⟨hub, hm⟩,
      preconnected_of_spine_inter w hm fun n => preconnected_spine_inter_ball w n hub r⟩⟩
  · obtain ⟨n, hn⟩ := exists_coord_ne_zero hx
    have hrad : 0 < (w n).val * x.val n :=
      mul_pos (w n).property.1 (lt_of_le_of_ne (x.property.1 n).1 hn.symm)
    let e := min r ((w n).val * x.val n)
    have he : 0 < e := lt_min hr hrad
    have hm := Metric.mem_ball_self (x := x) he
    refine ⟨_, (Metric.ball_subset_ball (min_le_left _ _)).trans hU,
      Metric.isOpen_ball, hm, ⟨⟨x, hm⟩, ?_⟩⟩
    have hsub : Metric.ball x e ⊆ range (spine n) := by
      intro y hy
      have hny : y.val n ≠ 0 := by
        intro hzero
        change dist (embed w y) (embed w x) < e at hy
        have hle := BoundedContinuousFunction.dist_coe_le_dist
          (f := embed w y) (g := embed w x) n
        rw [embed_apply, embed_apply, hzero, mul_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hrad] at hle
        exact (not_lt_of_ge ((min_le_right _ _).trans hle)) hy
      exact ⟨coord n y, project_self_of_ne_zero hny⟩
    have h := preconnected_spine_inter_ball w n x e
    rwa [inter_eq_right.mpr hsub] at h

lemma project_spine (n : ℕ) (t : Radius) : project n (spine n t) = spine n t := by
  have h : coord n (spine n t) = t := by
    apply Subtype.ext
    change (if n = n then t.val else 0) = t.val
    simp
  simp only [project, h]

lemma project_image_eq (n : ℕ) {s : Set Star} (hh : hub ∈ s) :
    project n '' s = range (spine n) ∩ s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rcases project_eq_self_or_hub n y with h | h <;> rwa [h]
  · rintro ⟨⟨t, rfl⟩, hx⟩
    exact ⟨spine n t, hx, project_spine n t⟩

lemma single_spine_without_hub (w : Weight) {s : Set Star}
    (hs : @IsConnected Star (topology w) s) (hh : hub ∉ s) :
    ∃ n, ∀ x ∈ s, project n x = x := by
  let _ := metric w
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨n, hn⟩ := exists_coord_ne_zero (fun h => hh (h ▸ hx))
  let U (i : ℕ) : Set Star := {y | y.val i ≠ 0}
  let V : Set Star := ⋃ i, ⋃ (_ : i ≠ n), U i
  have hU (i : ℕ) : IsOpen (U i) :=
    (isClosed_eq (continuous_val w i) continuous_const).isOpen_compl
  have hV : IsOpen V := isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have hUV : Disjoint (U n) V := by
    refine disjoint_left.mpr fun y hyn hyv => ?_
    change y ∈ ⋃ i, ⋃ (_ : i ≠ n), U i at hyv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyv
    obtain ⟨hin, hyi⟩ := mem_iUnion.mp hi
    exact mul_ne_zero hyi hyn (y.property.2 i n hin)
  have hcover : s ⊆ U n ∪ V := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_coord_ne_zero (fun h => hh (h ▸ hy))
    by_cases hin : i = n
    · subst i
      exact Or.inl hi
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hin, hi⟩⟩)
  have hsub := hs.isPreconnected.subset_left_of_subset_union (hU n) hV hUV hcover ⟨x, hx, hn⟩
  exact ⟨n, fun y hy => project_self_of_ne_zero (hsub hy)⟩

-- A projection is continuous from either metric to either metric.
lemma connected_transfer (w v : Weight) (s : Set Star)
    (hs : @IsConnected Star (topology w) s) :
    @IsConnected Star (topology v) s := by
  refine ⟨hs.1, ?_⟩
  have hp (n : ℕ) : @IsPreconnected Star (topology v) (project n '' s) :=
    @IsPreconnected.image Star Star (topology w) (topology v) s hs.2 (project n)
      (@Continuous.continuousOn Star Star (topology w) (topology v) (project n) s
        (continuous_project w v n))
  by_cases hh : hub ∈ s
  · apply preconnected_of_spine_inter v hh
    intro n
    simpa only [project_image_eq n hh] using hp n
  · obtain ⟨n, hn⟩ := single_spine_without_hub w hs hh
    have heq : project n '' s = s := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [hn x hx] using hx
      · intro hy
        exact ⟨y, hy, hn y hy⟩
    simpa only [heq] using hp n

noncomputable def endpoint (n : ℕ) : Star := spine n ⟨1, zero_le_one, le_rfl⟩

lemma dist_endpoint (w : Weight) (n : ℕ) :
    letI := metric w
    dist (endpoint n) hub = (w n).val := by
  let _ := metric w
  change dist (embed w (endpoint n)) (embed w hub) = (w n).val
  have h (i : ℕ) : dist (embed w (endpoint n) i) (embed w hub i) =
      if i = n then (w n).val else 0 := by
    change dist ((w i).val * (if i = n then 1 else 0)) ((w i).val * 0) = _
    split_ifs with hi
    · subst i
      simp [abs_of_pos (w n).property.1]
    · simp
  refine le_antisymm ((BoundedContinuousFunction.dist_le (w n).property.1.le).mpr ?_) ?_
  · intro i
    rw [h]
    split_ifs
    · exact le_rfl
    · exact (w n).property.1.le
  · have hdiag : dist (embed w (endpoint n) n) (embed w hub n) = (w n).val := by
      rw [h, if_pos rfl]
    exact hdiag ▸ BoundedContinuousFunction.dist_coe_le_dist
      (f := embed w (endpoint n)) (g := embed w hub) n

lemma topology_ne : topology uniformWeight ≠ topology shrinkingWeight := by
  intro heq
  have h : Tendsto endpoint atTop (@nhds Star (topology shrinkingWeight) hub) := by
    let _ := metric shrinkingWeight
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_endpoint]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← heq] at h
  let _ := metric uniformWeight
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  have hlt := hn n le_rfl
  rw [dist_endpoint] at hlt
  exact lt_irrefl (1 : ℝ) hlt

end OMA.Hedgehog126897

open OMA.Hedgehog126897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  exact topology_ne (h Star (metric uniformWeight) (metric shrinkingWeight)
    (complete uniformWeight) (connected uniformWeight) (locallyConnected uniformWeight)
    (complete shrinkingWeight) (connected shrinkingWeight) (locallyConnected shrinkingWeight)
    (fun s => ⟨connected_transfer uniformWeight shrinkingWeight s,
      connected_transfer shrinkingWeight uniformWeight s⟩))

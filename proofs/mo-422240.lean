import OMAStatements.S_mo_422240

open Set Filter MeasureTheory Real
open scoped Topology ContDiff ENNReal NNReal

namespace OMA.S_mo_422240

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}

/-- Integrate a coefficient after arbitrary weakly measurable pullbacks.
The integral only ever takes values in the scalar field. -/
lemma coeff {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => Y) ℝ)
    (hm : ∀ v, Measurable (fun x => M x v))
    (hb : ∀ᵐ x ∂μ, ‖M x‖ ≤ δ) (hd : 0 ≤ δ) :
    ∃ q : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ,
      ‖q‖ ≤ ‖p‖ * δ^n * μ.real univ ∧
      ∀ w, q w = ∫ x, p (fun i => M x (w i)) ∂μ := by
  let c : Ω → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ :=
    fun x => p.compContinuousLinearMap (fun _ => M x)
  have hbound (w : Fin n → X) :
      ∀ᵐ x ∂μ, ‖c x w‖ ≤ ‖p‖ * δ^n * ∏ i, ‖w i‖ := by
    filter_upwards [hb] with x hx
    refine ((c x).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun i _ => norm_nonneg (w i)))
    refine (p.norm_compContinuousLinearMap_le (fun _ => M x)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg _)
  have hint (w : Fin n → X) : Integrable (fun x => c x w) μ := by
    refine Integrable.of_bound ?_ _ (hbound w)
    exact (p.cont.measurable.comp (measurable_pi_lambda _ (fun i => hm (w i)))).aestronglyMeasurable
  let t : MultilinearMap ℝ (fun _ : Fin n => X) ℝ := {
    toFun := fun w => ∫ x, c x w ∂μ
    map_update_add' := by
      intro _ w i a b
      simp only [ContinuousMultilinearMap.map_update_add]
      exact integral_add (hint _) (hint _)
    map_update_smul' := by
      intro _ w i a b
      simp only [ContinuousMultilinearMap.map_update_smul]
      exact integral_smul _ _ }
  have ht (w : Fin n → X) : ‖t w‖ ≤ ‖p‖ * δ^n * μ.real univ * ∏ i, ‖w i‖ := by
    rw [mul_right_comm]
    exact norm_integral_le_of_norm_le_const (hbound w)
  exact ⟨t.mkContinuous _ ht, t.mkContinuous_norm_le (by positivity) ht, fun _ => rfl⟩

end

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}
variable {f : Y → ℝ} {p : FormalMultilinearSeries ℝ Y ℝ} {z : Y} {r : ℝ≥0∞}

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma small_sum (h : HasFPowerSeriesOnBall f p z r) (hd : 0 ≤ δ)
    (hr : ENNReal.ofReal (δ*2) < r) :
    Summable (fun n => ‖p n‖ * (δ*2)^n) := by
  let t : ℝ≥0 := ⟨δ*2, by positivity⟩
  exact p.summable_norm_mul_pow (r := t) (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hr.trans_le h.r_le)

lemma small_eval (h : HasFPowerSeriesOnBall f p z r)
    (hm : ∀ v, Measurable (fun x => M x v))
    (hb : ∀ᵐ x ∂μ, ‖M x‖ ≤ δ) (hd : 0 ≤ δ)
    (hr : ENNReal.ofReal (δ*2) < r) {w : X} (hw : w ∈ Metric.eball 0 2) :
    Integrable (fun x => f (z + M x w)) μ ∧
    HasSum (fun n => ∫ x, p n (fun _ => M x w) ∂μ) (∫ x, f (z + M x w) ∂μ) := by
  have hw' : ‖w‖ < 2 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hw
    exact hw
  have hb' : ∀ᵐ x ∂μ, ‖M x w‖ ≤ δ*2 := by
    filter_upwards [hb] with x hx
    exact ((M x).le_opNorm w).trans (mul_le_mul hx hw'.le (norm_nonneg _) hd)
  let C := fun n => ‖p n‖ * (δ*2)^n
  let F := fun n x => p n (fun _ => M x w)
  have hc : Summable C := small_sum h hd hr
  have hf (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((p n).cont.measurable.comp (measurable_pi_lambda _ (fun _ => hm w))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ n, ‖F n x‖ ≤ C n := by
    filter_upwards [hb'] with x hx n
    refine ((p n).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg _)
  have hs : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (f (z + M x w)) := by
    filter_upwards [hb'] with x hx
    apply h.hasSum
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal hx).trans_lt hr
  constructor
  · refine Integrable.of_bound ?_ (∑' n, C n) ?_
    · exact (AEStronglyMeasurable.tsum hf).congr (hs.mono fun _ e => e.tsum_eq)
    · filter_upwards [hs, hbound] with x hx hh
      exact hx.norm_le_of_bounded hc.hasSum hh
  · exact hasSum_integral_of_dominated_convergence (fun n _ => C n) hf
      (fun n => hbound.mono fun _ e => e n) (Eventually.of_forall fun _ => hc)
      (integrable_const _) hs

end

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}
variable {f : Y → ℝ} {p : FormalMultilinearSeries ℝ Y ℝ} {z : Y} {r : ℝ≥0∞}

/-- Pull back and integrate on a common smaller ball. -/
lemma pullback (h : HasFPowerSeriesOnBall f p z r)
    (hm : ∀ v, Measurable (fun x => M x v))
    (hb : ∀ᵐ x ∂μ, ‖M x‖ ≤ δ) (hd : 0 ≤ δ)
    (hr : ENNReal.ofReal (δ*2) < r) :
    ∃ q : FormalMultilinearSeries ℝ X ℝ,
      HasFPowerSeriesOnBall (fun w => ∫ x, f (z + M x w) ∂μ) q 0 2 := by
  choose q hq he using fun n => coeff (p n) hm hb hd
  refine ⟨q, ?_, by norm_num, ?_⟩
  · let Q : FormalMultilinearSeries ℝ X ℝ := q
    have hs : Summable (fun n => ‖Q n‖ * (↑(2:ℝ≥0) : ℝ)^n) := by
      push_cast
      refine ((small_sum h hd hr).mul_right (μ.real univ)).of_nonneg_of_le
        (fun n => by positivity) (fun n => ?_)
      calc
        _ ≤ ‖p n‖ * δ^n * μ.real univ * 2^n := by
          exact mul_le_mul_of_nonneg_right (hq n) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    simpa using Q.le_radius_of_summable_norm hs
  · intro w hw
    simp only [he, zero_add]
    exact (small_eval h hm hb hd hr hw).2

end

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}

def Good (μ : Measure Ω) (f : Y → ℝ) (A : Ω → Y) (L : Ω → X →L[ℝ] Y) : Prop :=
  (∀ᶠ v in 𝓝 (0:X), Integrable (fun x => f (A x + L x v)) μ) ∧
  AnalyticAt ℝ (fun v => ∫ x, f (A x + L x v) ∂μ) 0

/-- One extra coordinate absorbs the shift, leaving room to re-expand
about the point corresponding to the original parameter. -/
lemma shifted {f : Y → ℝ} {p : FormalMultilinearSeries ℝ Y ℝ} {z : Y} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p z r) (hd : 0 < δ)
    (hr : ENNReal.ofReal (δ*2) < r)
    {A : Ω → Y} (ha : Measurable A) (hz : ∀ᵐ x ∂μ, ‖A x-z‖ ≤ δ/2)
    {L : Ω → X →L[ℝ] Y} (hl : ∀ v, Measurable (fun x => L x v))
    {B : ℝ} (hb : 0 < B) (hB : ∀ x, ‖L x‖ ≤ B) :
    Good μ f A L := by
  let a := δ/2/B
  have ha' : 0 < a := by unfold a; positivity
  let M := fun x => ((ContinuousLinearMap.id ℝ ℝ).smulRight (A x-z)).coprod (a • L x)
  have hM (x : Ω) (w : ℝ × X) : M x w = w.1 • (A x-z) + a • L x w.2 := rfl
  have hm (w : ℝ × X) : Measurable (fun x => M x w) := by
    simp only [hM]
    exact (measurable_const.smul (ha.sub measurable_const)).add (measurable_const.smul (hl _))
  have hm' : ∀ᵐ x ∂μ, ‖M x‖ ≤ δ := by
    filter_upwards [hz] with x hx
    refine (M x).opNorm_le_bound hd.le fun w => ?_
    rw [hM]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha'.le]
    have hw : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hw' : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    calc
      _ ≤ ‖w‖ * (δ/2) + a * (B * ‖w‖) := by
        exact add_le_add (mul_le_mul hw hx (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (((L x).le_opNorm _).trans
            (mul_le_mul (hB x) hw' (norm_nonneg _) hb.le)) ha'.le)
      _ = _ := by unfold a; field_simp; ring
  let T := fun v : X => ((1:ℝ), a⁻¹ • v)
  have ht : AnalyticAt ℝ T 0 := analyticAt_const.prod (analyticAt_const.smul analyticAt_id)
  have ht' : T 0 ∈ Metric.eball 0 2 := by
    simp only [T, Metric.mem_eball, edist_dist, dist_zero_right, Prod.norm_def]
    norm_num
  have he (v : X) (x : Ω) : z + M x (T v) = A x + L x v := by
    simp only [hM, T, one_smul, map_smul, smul_inv_smul₀ ha'.ne']
    abel
  constructor
  · filter_upwards [ht.continuousAt (Metric.isOpen_eball.mem_nhds ht')] with v hv
    simpa only [he] using (small_eval h hm hm' hd.le hr (w := T v) hv).1
  · obtain ⟨q,hq⟩ := pullback h hm hm' hd.le hr
    simpa only [Function.comp_def, he] using (hq.analyticAt_of_mem ht').comp ht

end

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}
variable {f : Y → ℝ} {A : Ω → Y} {L : Ω → X →L[ℝ] Y}

omit [IsFiniteMeasure μ] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma Good.join {s t : Set Ω} (hs : Good (μ.restrict s) f A L)
    (ht : Good (μ.restrict t) f A L) (hd : Disjoint s t) (hm : MeasurableSet t) :
    Good (μ.restrict (s ∪ t)) f A L := by
  constructor
  · filter_upwards [hs.1,ht.1] with v hv hw
    exact IntegrableOn.union hv hw
  · refine (hs.2.add ht.2).congr ?_
    filter_upwards [hs.1,ht.1] with v hv hw
    exact (setIntegral_union hd hm hv hw).symm

omit [IsFiniteMeasure μ] [SecondCountableTopology Y] in
lemma Good.cover {ι : Type} (U : ι → Set Y) (hm : ∀ i, IsOpen (U i))
    (ha : Measurable A)
    (hl : ∀ i, ∀ s : Set Ω, MeasurableSet s → (∀ x ∈ s, A x ∈ U i) →
      Good (μ.restrict s) f A L)
    (t : Finset ι) (s : Set Ω) (hs : MeasurableSet s)
    (hc : ∀ x ∈ s, A x ∈ ⋃ i ∈ t, U i) :
    Good (μ.restrict s) f A L := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have he : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by simpa using hc x hx
    simp [he, Good, analyticAt_const]
  | @insert i t _ ih =>
    let V := A ⁻¹' U i
    have hv : MeasurableSet V := ha (hm i).measurableSet
    have h1 := hl i (s ∩ V) (hs.inter hv) (fun _ hx => hx.2)
    have h2 : Good (μ.restrict (s \ V)) f A L := by
      apply ih _ (hs.diff hv)
      intro x hx
      obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hc x hx.1)
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact (hx.2 he).elim
      · exact mem_iUnion₂.mpr ⟨j,h,he⟩
    rw [← inter_union_sdiff s V]
    exact h1.join h2 (disjoint_sdiff_right.mono_left inter_subset_right) (hs.diff hv)

end

section

variable {Ω X Y : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {M : Ω → X →L[ℝ] Y} {δ : ℝ}

lemma integrated {f : Y → ℝ} {K : Set Y} (hk : IsCompact K)
    (hf : ∀ z ∈ K, AnalyticAt ℝ f z)
    {A : Ω → Y} {L : Ω → X →L[ℝ] Y} (ha : Measurable A) (hak : ∀ x, A x ∈ K)
    (hl : ∀ v, Measurable (fun x => L x v)) (hb : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) :
    Good μ f A L := by
  obtain ⟨B,hB⟩ := hb
  have hloc (z : K) : ∃ U : Set Y, IsOpen U ∧ z.val ∈ U ∧
      ∀ s : Set Ω, MeasurableSet s → (∀ x ∈ s, A x ∈ U) → Good (μ.restrict s) f A L := by
    obtain ⟨p,r,hp⟩ := hf z z.property
    obtain ⟨d,hd,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    let δ := (d:ℝ) / 2
    have hd'' : 0 < δ := half_pos hd'
    refine ⟨Metric.ball z.val (δ/2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd''), ?_⟩
    intro s hs hy
    refine shifted hp hd'' ?_ ha ?_ hl (B := max B 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (fun x => (hB x).trans (le_max_left _ _))
    · rw [show δ * 2 = d by unfold δ; ring, ENNReal.ofReal_coe_nnreal]
      exact hr
    · filter_upwards [ae_restrict_mem hs] with x hx
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp (hy x hx)).le
  choose U hu hz hgood using hloc
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U hu (fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,hz ⟨y,hy⟩⟩)
  simpa using Good.cover U hu ha hgood t univ MeasurableSet.univ (fun x _ => ht (hak x))

end

section

variable {n m : ℕ}

lemma smooth_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Fin n → X → ℝ) {x : X} (hf : ∀ i, ContDiffAt ℝ ω (f i) x) (s : Finset (Fin n)) :
    ContDiffAt ℝ ω (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiffAt_const : ContDiffAt ℝ ω (fun _ : X => (1:ℝ)) x)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

lemma chart_density {e : Point m × Point m → Point m} {g : MetricField m}
    {z : Jet n m} (he : AnalyticAt ℝ e z.1) (hg : AnalyticAt ℝ g (e z.1))
    (hp : 0 < (gram e g z).det) : AnalyticAt ℝ (density e g) z := by
  have hu : ContDiffAt ℝ ω (fun y : Jet n m => y.1) z := contDiffAt_fst
  have hv (i : Fin n) : ContDiffAt ℝ ω
      (fun y : Jet n m => fderiv ℝ e y.1 (y.2 i)) z :=
    (he.fderiv.contDiffAt.comp z hu).clm_apply ((contDiffAt_apply ℝ _ i z.2).comp z contDiffAt_snd)
  have hg' (i j : Fin n) : ContDiffAt ℝ ω (fun y => gram e g y i j) z :=
    (((hg.comp he).contDiffAt.comp z hu).clm_apply (hv i)).clm_apply (hv j)
  have hdet : ContDiffAt ℝ ω (fun y => (gram e g y).det) z := by
    simp only [Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    exact smooth_mul (fun i y => gram e g y (σ i) i) (fun i => hg' (σ i) i) _
  exact (hdet.sqrt hp.ne').analyticAt

lemma normal_analytic (z : NormalData n m) : AnalyticAt ℝ normal z := by
  apply ContDiffAt.analyticAt
  unfold normal
  apply ContDiffAt.prodMk
  · fun_prop
  · apply contDiffAt_pi.mpr
    intro i
    fun_prop

end

section

lemma chart {n m : ℕ} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {J : Y → Jet n m} (hJ : ∀ z, AnalyticAt ℝ J z) :
    VolumeAnalytic n m J := by
  intro ι X _ _ _ e g K hk h Ω _ μ _ A L ha hak hl hb
  have H (i : ι) : Good (μ i) (density (e i) (g i) ∘ J) (A i) (L i) := by
    refine integrated (hk i) ?_ (ha i) (hak i) (hl i) (hb i)
    intro z hz
    obtain ⟨he,hg,hp⟩ := h i z hz
    exact (chart_density he hg hp).comp (hJ z)
  constructor
  · exact eventually_all.mpr fun i => (H i).1
  · apply ContDiffAt.analyticAt
    exact ContDiffAt.sum fun i _ => (H i).2.contDiffAt

end

end OMA.S_mo_422240

open OMA.S_mo_422240

theorem OMA.solution : type_of% @OMA.S_mo_422240.main := by
  intro n m
  exact ⟨chart (fun _ => analyticAt_id), chart normal_analytic⟩

import OMAStatements.S_mo_479235

/-!
At exponent q, use convex sets of centers with a prescribed eventual
error bound, viewed inside the Hilbert space L². Weak compactness gives
a point in all of their norm closures. The crucial closure step loses
a little integrability, passing from q to p < q by a small-set estimate.
With q arbitrary this loss disappears. The same estimate converts the
tube condition into bounds on the asymptotic errors. Markov's inequality
at arbitrarily high exponents gives the converse.
-/

open Set Filter Topology MeasureTheory NormedSpace InnerProductSpace
open scoped ENNReal

namespace OMA.S_mo_479235

section

/-- Hilbert-space compactness, phrased for convex sets that need not be closed. -/
lemma common_center {ι E : Type*} [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : ι → Set E) (hd : Directed (· ⊇ ·) S)
    (hne : ∀ i, (S i).Nonempty) (hb : ∀ i, Bornology.IsBounded (S i))
    (hc : ∀ i, Convex ℝ (S i)) : ∃ x, ∀ i, x ∈ closure (S i) := by
  let W := toWeakSpace ℝ E
  have surj : Function.Surjective (inclusionInDoubleDualWeak ℝ E) := by
    intro y
    let g : StrongDual ℝ E := (StrongDual.toWeakDual.symm y).comp
      (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨W ((toDual ℝ E).symm g), ?_⟩
    apply StrongDual.toWeakDual.symm.injective
    ext f
    obtain ⟨v, rfl⟩ := (toDual ℝ E).surjective f
    change (toDual ℝ E v) ((toDual ℝ E).symm g) = g v
    rw [toDual_apply_apply, real_inner_comm, toDual_symm_apply]
  let K := fun i => closure (W '' S i)
  have hK (i) : IsCompact (K i) := by
    apply isCompact_closure_of_isBounded
    · rw [preimage_image_eq _ W.injective]
      exact hb i
    · rw [range_eq_univ.mpr surj]
      exact subset_univ _
  have hD : Directed (· ⊇ ·) K := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, closure_mono (image_mono hi), closure_mono (image_mono hj)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hD (fun i => ((hne i).image W).closure) hK (fun i => isClosed_closure)
  obtain ⟨x, rfl⟩ := W.surjective z
  refine ⟨x, fun i => ?_⟩
  have hx : W x ∈ closure (W '' S i) := mem_iInter.mp hz i
  rw [← (hc i).toWeakSpace_closure ℝ] at hx
  exact (W.injective.mem_set_image).mp hx

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {p q : ℝ} {a b : ℝ≥0∞} {h : Ω → ℝ}

lemma cost_eq (hh : MemLp h (ENNReal.ofReal p) μ) :
    cost μ f p h = limsup (fun i => eLpNorm (f i - h) (ENNReal.ofReal p) μ) atTop :=
  le_antisymm (iInf_le _ hh) (le_iInf fun _ => le_rfl)

lemma finite_cost (ht : cost μ f p h < ∞) : MemLp h (ENNReal.ofReal p) μ :=
  (iInf_lt_iff.mp ht).choose

variable [IsProbabilityMeasure μ]

lemma cost_mono (hf : ∀ i, AEStronglyMeasurable (f i) μ) (h : Ω → ℝ) :
    Monotone (fun p => cost μ f p h) := by
  intro p q hpq
  apply le_iInf
  intro hh
  refine (iInf_le _ (hh.mono_exponent (ENNReal.ofReal_le_ofReal hpq))).trans ?_
  exact limsup_le_limsup (Eventually.of_forall fun i =>
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq) ((hf i).sub hh.1))

lemma radius_mono (hf : ∀ i, AEStronglyMeasurable (f i) μ) : Monotone (radius μ f) :=
  fun _ _ hpq => iInf_mono fun h => cost_mono hf h hpq

lemma one_le_exp (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa using ENNReal.ofReal_le_ofReal hp

lemma small_bad_set (hp : 1 ≤ p) (hpq : p < q)
    (hh : AEStronglyMeasurable h μ) (t : ℝ) (ht : 0 ≤ t) :
    eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal t +
      eLpNorm h (ENNReal.ofReal q) μ * μ {x | t ≤ ‖h x‖} ^ (1 / p - 1 / q) := by
  let s := toMeasurable μ {x | t ≤ ‖h x‖}
  have hs : MeasurableSet s := measurableSet_toMeasurable ..
  have hi : h = sᶜ.indicator h + s.indicator h := by
    ext x
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hlo : eLpNorm (sᶜ.indicator h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal t := by
    have hbd : ∀ᵐ x ∂μ, ‖sᶜ.indicator h x‖ ≤ t := by
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ s
      · simpa [hx] using ht
      · have hx' : ‖h x‖ < t := lt_of_not_ge fun htx =>
          hx (subset_toMeasurable μ _ htx)
        simpa [hx] using hx'.le
    simpa using eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hbd
  conv_lhs => rw [hi]
  refine (eLpNorm_add_le (hh.indicator hs.compl) (hh.indicator hs) (one_le_exp hp)).trans
    (add_le_add hlo ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpq.le)
    hh.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
  have he : μ s = μ {x | t ≤ ‖h x‖} := measure_toMeasurable ..
  rw [he]
  exact mul_le_mul_left (eLpNorm_restrict_le h _ _ _) _

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {p q R : ℝ} {a b : ℝ≥0∞} {h : Ω → ℝ}

/-- Control in measure plus one higher moment controls the limiting lower moment. -/
lemma moment_of_tube [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hpq : p < q) (hR : 0 ≤ R)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : b < ∞) (hbq : ∀ᶠ i in atTop, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ b)
    (hm : ∀ t : ℝ, R < t → Tendsto (fun i => μ {x | t ≤ ‖f i x‖}) atTop (𝓝 0)) :
    limsup (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) atTop ≤ ENNReal.ofReal R := by
  rw [limsup_le_iff]
  intro c hc
  obtain ⟨d, hRd, hdc⟩ := exists_between hc
  have hd := (hdc.trans_le le_top).ne
  have ht := (ENNReal.ofReal_lt_iff_lt_toReal hR hd).mp hRd
  have he : 0 < 1 / p - 1 / q := by
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hpq)
  have hz := ENNReal.Tendsto.const_mul ((hm d.toReal ht).ennrpow_const (1 / p - 1 / q))
    (a := b) (Or.inr hb.ne)
  rw [ENNReal.zero_rpow_of_pos he, mul_zero] at hz
  have hl := hz.const_add d
  rw [add_zero] at hl
  filter_upwards [hbq, hl.eventually (gt_mem_nhds hdc)] with i hi hi'
  refine lt_of_le_of_lt ((small_bad_set hp hpq (hf i) d.toReal ENNReal.toReal_nonneg).trans ?_) hi'
  rw [ENNReal.ofReal_toReal hd]
  exact add_le_add le_rfl (mul_le_mul_left hi _)

lemma bounded_data (hp : 1 ≤ p) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hh : MemLp h (ENNReal.ofReal p) μ)
    (he : ∀ᶠ i in atTop, eLpNorm (f i - h) (ENNReal.ofReal p) μ ≤ b) (hb : b < ∞) :
    limsup (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) atTop < ∞ := by
  refine lt_of_le_of_lt (limsup_le_of_le ?_ ?_) (ENNReal.add_lt_top.mpr ⟨hb, hh.2⟩)
  · isBoundedDefault
  filter_upwards [he] with i hi
  have hi' := eLpNorm_add_le ((hf i).sub hh.1) hh.1 (one_le_exp hp)
  rw [sub_add_cancel] at hi'
  exact hi'.trans (add_le_add hi le_rfl)

lemma tail_of_moments (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hR : 0 ≤ R)
    (hc : ∀ p : ℝ, 1 ≤ p →
      limsup (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) atTop ≤ ENNReal.ofReal R)
    (t : ℝ) (ht : R < t) :
    Tendsto (fun i => μ {x | t ≤ ‖f i x‖}) atTop (𝓝 0) := by
  have ht₀ := hR.trans_lt ht
  have htn := (ENNReal.ofReal_pos.mpr ht₀).ne'
  obtain ⟨d, hRd, hdt⟩ := exists_between ((ENNReal.ofReal_lt_ofReal_iff ht₀).mpr ht)
  have hb : (ENNReal.ofReal t)⁻¹ * d < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl htn) (.inl ENNReal.ofReal_ne_top),
      one_mul]
    exact hdt
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨p, hp, hv⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((ENNReal.tendsto_rpow_atTop_of_base_lt_one hb).eventually (gt_mem_nhds hε))).exists
  have hp₀ : 0 ≤ p := by linarith
  filter_upwards [eventually_lt_of_limsup_lt ((hc p hp).trans_lt hRd)] with i hi
  have hl := meas_ge_le_mul_pow_eLpNorm_enorm μ (ne_of_gt (zero_lt_one.trans_le (one_le_exp hp)))
    ENNReal.ofReal_ne_top (hf i) htn (fun hh => (ENNReal.ofReal_ne_top hh).elim)
  rw [ENNReal.toReal_ofReal hp₀, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀] at hl
  refine le_trans (measure_mono ?_) (hl.trans ((ENNReal.rpow_le_rpow
    (mul_le_mul_right hi.le _) hp₀).trans hv.le))
  intro x hx
  exact (ENNReal.ofReal_le_ofReal hx).trans_eq (ofReal_norm (f i x))

lemma tube_iff [IsProbabilityMeasure μ] (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hR : 0 ≤ R) :
    (⨆ p : ℝ, cost μ f p h) ≤ ENNReal.ofReal R ↔ Tube μ f h R := by
  rw [iSup_le_iff]
  constructor
  · intro H
    have hmem (p) := finite_cost ((H p).trans_lt ENNReal.ofReal_lt_top)
    have Herr (p) := (cost_eq (f := f) (hmem p)).symm.le.trans (H p)
    constructor
    · intro p hp
      obtain ⟨b, hRb, hb⟩ := exists_between (ENNReal.ofReal_lt_top (r := R))
      exact ⟨hmem p, bounded_data hp hf (hmem p)
        ((eventually_lt_of_limsup_lt ((Herr p).trans_lt hRb)).mono fun _ hi => hi.le) hb⟩
    · exact tail_of_moments (f := fun i => f i - h)
        (fun i => (hf i).sub (hmem 1).1) hR (fun p _ => Herr p)
  · intro H p
    let u := max p 1
    have hu : 1 ≤ u := le_max_right _ _
    let q := u + 1
    have huq : u < q := by dsimp [q]; linarith
    obtain ⟨hmu, _⟩ := H.1 u hu
    obtain ⟨hmq, hfq⟩ := H.1 q (hu.trans huq.le)
    obtain ⟨b, hfb, hb⟩ := exists_between hfq
    refine (cost_mono hf h (le_max_left p 1)).trans ?_
    change cost μ f u h ≤ ENNReal.ofReal R
    rw [cost_eq hmu]
    refine moment_of_tube (f := fun i => f i - h) hu huq hR
      (fun i => (hf i).sub hmu.1) (ENNReal.add_lt_top.mpr ⟨hb, hmq.2⟩) ?_ H.2
    filter_upwards [eventually_lt_of_limsup_lt hfb] with i hi
    exact (eLpNorm_sub_le (hf i) hmq.1 (one_le_exp (hu.trans huq.le))).trans
      (add_le_add hi.le le_rfl)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {p q : ℝ} {a b : ℝ≥0∞}

/-- Centers subject to an eventual norm bound. -/
def centers (μ : Measure Ω) (f : ℕ → Ω → ℝ) (q : ℝ) (b : ℝ≥0∞) :
    Set (Lp ℝ 2 μ) :=
  {u | ∀ᶠ i in atTop, eLpNorm (f i - ⇑u) (ENNReal.ofReal q) μ ≤ b}

lemma centers_convex (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hq : 1 ≤ q) (b : ℝ≥0∞) : Convex ℝ (centers μ f q b) := by
  intro u hu v hv x y hx hy hxy
  change ∀ᶠ i in atTop, eLpNorm (f i - ⇑(x • u + y • v)) (ENNReal.ofReal q) μ ≤ b
  filter_upwards [hu, hv] with i hi hj
  have he : (f i - ⇑(x • u + y • v)) =ᵐ[μ]
      (x • (f i - ⇑u) + y • (f i - ⇑v)) := by
    filter_upwards [Lp.coeFn_add (x • u) (y • v), Lp.coeFn_smul x u, Lp.coeFn_smul y v]
      with z hz hxz hyz
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [hz, hxz, hyz]
    linear_combination -(f i z) * hxy
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_add_le (((hf i).sub (Lp.aestronglyMeasurable u)).const_smul x)
    (((hf i).sub (Lp.aestronglyMeasurable v)).const_smul y) (one_le_exp hq)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  refine (add_le_add (mul_le_mul_right hi _) (mul_le_mul_right hj _)).trans ?_
  rw [← add_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg hx,
    abs_of_nonneg hy, ← ENNReal.ofReal_add hx hy, hxy, ENNReal.ofReal_one, one_mul]

lemma centers_bound (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hq : 1 ≤ q) (hfa : ∀ᶠ i in atTop, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ a)
    {u : Lp ℝ 2 μ} (hu : u ∈ centers μ f q b) :
    eLpNorm (⇑u) (ENNReal.ofReal q) μ ≤ a + b := by
  obtain ⟨i, hi, hj⟩ := (hfa.and hu).exists
  have h := eLpNorm_sub_le (hf i) ((hf i).sub (Lp.aestronglyMeasurable u)) (one_le_exp hq)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add hi hj)

variable [IsProbabilityMeasure μ]

lemma centers_mono (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hpq : p ≤ q) (hba : b ≤ a) : centers μ f q b ⊆ centers μ f p a := by
  intro u hu
  exact hu.mono fun i hi => (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
    ((hf i).sub (Lp.aestronglyMeasurable u))).trans (hi.trans hba)

lemma centers_nonempty (hq : 2 ≤ q)
    (hb : radius μ f q < b) : (centers μ f q b).Nonempty := by
  obtain ⟨h, hh⟩ := iInf_lt_iff.mp hb
  have hmem := finite_cost (hh.trans_le le_top)
  have h₂ := hmem.mono_exponent (show 2 ≤ ENNReal.ofReal q by
    simpa using ENNReal.ofReal_le_ofReal hq)
  rw [cost_eq hmem] at hh
  refine ⟨h₂.toLp h, ?_⟩
  change ∀ᶠ i in atTop, eLpNorm (f i - ⇑(h₂.toLp h)) (ENNReal.ofReal q) μ ≤ b
  filter_upwards [eventually_lt_of_limsup_lt hh] with i hi
  exact (eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub h₂.coeFn_toLp)).le.trans hi.le

lemma centers_bounded (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hq : 2 ≤ q) (hr : radius μ f q < ∞) (hb : b < ∞) :
    Bornology.IsBounded (centers μ f q b) := by
  have hq₁ : 1 ≤ q := by linarith
  obtain ⟨h, hh⟩ := iInf_lt_iff.mp hr
  have hm := finite_cost hh
  rw [cost_eq hm] at hh
  obtain ⟨c, hc, hc'⟩ := exists_between hh
  have hfa := bounded_data hq₁ hf hm
    ((eventually_lt_of_limsup_lt hc).mono fun _ hi => hi.le) hc'
  obtain ⟨a, ha, ha'⟩ := exists_between hfa
  refine isBounded_iff_forall_norm_le.mpr ⟨(a + b).toReal, ?_⟩
  intro u hu
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ha', hb⟩).ne ?_
  exact (eLpNorm_le_eLpNorm_of_exponent_le (show 2 ≤ ENNReal.ofReal q by
    simpa using ENNReal.ofReal_le_ofReal hq) (Lp.aestronglyMeasurable u)).trans
      (centers_bound hf hq₁ ((eventually_lt_of_limsup_lt ha).mono fun _ hi => hi.le) hu)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {p q : ℝ} {a b : ℝ≥0∞}

/-- Norm closure in L² preserves the error bound at every lower exponent. -/
lemma closure_cost (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp : 1 ≤ p)
    (hpq : p < q) (hr : radius μ f q < ∞) (hb : b < ∞) {h : Lp ℝ 2 μ}
    (hx : h ∈ closure (centers μ f q b)) : cost μ f p (⇑h) ≤ b := by
  have hq := hp.trans hpq.le
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hr
  have hm := finite_cost hg
  rw [cost_eq hm] at hg
  obtain ⟨d, hd, hd'⟩ := exists_between hg
  have hfa := bounded_data hq hf hm
    ((eventually_lt_of_limsup_lt hd).mono fun _ hi => hi.le) hd'
  obtain ⟨a, ha, ha'⟩ := exists_between hfa
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.mp hx
  have hm' := tendstoInMeasure_of_tendsto_Lp hx
  have hbu (n) : eLpNorm (⇑(u n)) (ENNReal.ofReal q) μ ≤ a + b :=
    centers_bound hf hq ((eventually_lt_of_limsup_lt ha).mono fun _ hi => hi.le) (hu n)
  have hbh := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbu)
    hm' (fun n => Lp.aestronglyMeasurable (u n))
  have hab := ENNReal.add_lt_top.mpr ⟨ha', hb⟩
  have hmq : MemLp (⇑h) (ENNReal.ofReal q) μ :=
    ⟨Lp.aestronglyMeasurable _, hbh.trans_lt hab⟩
  have he : limsup (fun n => eLpNorm (⇑(u n) - ⇑h) (ENNReal.ofReal p) μ) atTop ≤ 0 := by
    rw [← ENNReal.ofReal_zero]
    refine moment_of_tube (f := fun n => ⇑(u n) - ⇑h) hp hpq le_rfl
      (fun n => (Lp.aestronglyMeasurable (u n)).sub hmq.1)
      (ENNReal.add_lt_top.mpr ⟨hab, hab⟩) ?_ (tendstoInMeasure_iff_norm.mp hm')
    exact Eventually.of_forall fun n =>
      (eLpNorm_sub_le (Lp.aestronglyMeasurable (u n)) hmq.1 (one_le_exp hq)).trans
        (add_le_add (hbu n) hbh)
  rw [cost_eq (hmq.mono_exponent (ENNReal.ofReal_le_ofReal hpq.le)), limsup_le_iff]
  intro c hc
  have hz : Tendsto (fun n => eLpNorm (⇑(u n) - ⇑h) (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun _ hε =>
      (eventually_lt_of_limsup_lt (he.trans_lt hε)).mono fun _ hn => hn.le
  have ht := hz.const_add b
  rw [add_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  have hu' := centers_mono hf hpq.le le_rfl (hu n)
  filter_upwards [hu'] with i hi
  have hh := eLpNorm_add_le ((hf i).sub (Lp.aestronglyMeasurable (u n)))
    ((Lp.aestronglyMeasurable (u n)).sub hmq.1) (one_le_exp hp)
  rw [sub_add_sub_cancel] at hh
  exact (hh.trans (add_le_add hi le_rfl)).trans_lt hn

/-- The lower bound for moving centers holds even for weak L² convergence. -/
lemma weak_liminf (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (u : ℕ → Lp ℝ 2 μ) (h : Lp ℝ 2 μ) (P : ℕ → ℝ)
    (hP : Tendsto P atTop atTop)
    (hw : Tendsto (fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) h))) :
    (⨆ p, cost μ f p (⇑h)) ≤ liminf (fun n => cost μ f (P n) (⇑(u n))) atTop := by
  apply iSup_le
  intro p
  by_contra! hc
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  have hbt := hb'.trans_le le_top
  let q := max p 1 + 1
  have hp₁ := le_max_right p (1 : ℝ)
  have hpq : max p 1 < q := by dsimp [q]; linarith
  have hq := hp₁.trans hpq.le
  have hz : ∃ᶠ n in atTop, cost μ f q (⇑(u n)) < b :=
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hb).and_eventually
      (hP.eventually (eventually_ge_atTop q))).mono fun n hn =>
      (cost_mono hf _ hn.2).trans_lt hn.1
  obtain ⟨n, hn⟩ := hz.exists
  have hr : radius μ f q < ∞ := ((iInf_le _ (⇑(u n))).trans_lt hn).trans hbt
  let W := toWeakSpace ℝ (Lp ℝ 2 μ)
  have hx : W h ∈ closure (W '' centers μ f q b) := by
    refine mem_closure_of_frequently_of_tendsto (hz.mono ?_) hw
    intro k hk
    rw [cost_eq (finite_cost (hk.trans hbt))] at hk
    exact mem_image_of_mem W (show u k ∈ centers μ f q b from
      (eventually_lt_of_limsup_lt hk).mono fun _ hi => hi.le)
  rw [← (centers_convex hf hq b).toWeakSpace_closure ℝ] at hx
  exact hb'.not_ge ((cost_mono hf (⇑h) (le_max_left p 1)).trans
    (closure_cost hf hp₁ hpq hr hbt (W.injective.mem_set_image.mp hx)))

lemma saddle (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    ∃ h, (⨆ p, cost μ f p h) ≤ ⨆ p, radius μ f p := by
  let R := ⨆ p, radius μ f p
  by_cases hR : R = ∞
  · exact ⟨0, le_trans le_top hR.symm.le⟩
  let I := {p : ℝ // 2 ≤ p} × {c : ℝ≥0∞ // R < c ∧ c < ∞}
  have hI : Nonempty I := by
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_top_iff_ne_top.mpr hR)
    exact ⟨⟨⟨2, le_rfl⟩, ⟨c, hc, hc'⟩⟩⟩
  have hrad (p) : radius μ f p ≤ R := le_iSup _ p
  let S := fun i : I => centers μ f i.1.1 i.2.1
  have hD : Directed (· ⊇ ·) S := by
    intro i j
    let k : I := (⟨max i.1.1 j.1.1, i.1.2.trans (le_max_left _ _)⟩,
      ⟨min i.2.1 j.2.1, lt_min i.2.2.1 j.2.2.1, (min_le_left _ _).trans_lt i.2.2.2⟩)
    exact ⟨k, centers_mono hf (le_max_left _ _) (min_le_left _ _),
      centers_mono hf (le_max_right _ _) (min_le_right _ _)⟩
  obtain ⟨h, hh⟩ := common_center S hD
    (fun i => centers_nonempty i.1.2 ((hrad _).trans_lt i.2.2.1))
    (fun i => centers_bounded hf i.1.2 ((hrad _).trans_lt (lt_top_iff_ne_top.mpr hR)) i.2.2.2)
    (fun i => centers_convex hf (le_trans (by norm_num : (1 : ℝ) ≤ 2) i.1.2) _)
  refine ⟨⇑h, iSup_le fun p => ?_⟩
  by_contra! hc
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  let q := max p 1 + 1
  have hu := le_max_right p (1 : ℝ)
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hpq : max p 1 < q := by dsimp [q]; linarith
  have hbt := hb'.trans_le le_top
  let i : I := (⟨q, hq⟩, ⟨b, hb, hbt⟩)
  exact hb'.not_ge ((cost_mono hf (⇑h) (le_max_left p 1)).trans
    (closure_cost hf hu hpq ((hrad _).trans_lt (lt_top_iff_ne_top.mpr hR)) hbt (hh i)))

end
end OMA.S_mo_479235

open OMA.S_mo_479235

theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro Ω m μ hm f hf
  have hf' (i) := (hf i).aestronglyMeasurable
  obtain ⟨h, hh⟩ := saddle hf'
  let F := fun u => ⨆ p, cost μ f p u
  have hle : (⨆ p, radius μ f p) ≤ ⨅ u, F u :=
    le_iInf fun u => iSup_le fun p => (iInf_le _ u).trans (le_iSup (fun q => cost μ f q u) p)
  have hge : (⨅ u, F u) ≤ ⨆ p, radius μ f p := (iInf_le F h).trans hh
  refine ⟨F, fun u => tendsto_atTop_iSup (cost_mono hf' u), fun _ _ hR => tube_iff hf' hR,
    weak_liminf hf', ?_, h, le_antisymm (hh.trans hle) (iInf_le F h)⟩
  rw [le_antisymm hge hle]
  exact tendsto_atTop_iSup (radius_mono hf')

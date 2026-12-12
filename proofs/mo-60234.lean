import OMAStatements.S_mo_60234

/-!
# Finite sections for convolution from Lᵖ to Lᑫ

Source: https://mathoverflow.net/questions/60234
Credit: @asieke. Question by Shaoming Guo. See also Hörmander,
Estimates for translation invariant operators in Lᵖ spaces (1960).
We use three independent limits. Cell averages recover continuous outputs.
For fixed smoothing, replacing the input by cell averages converges in
the Schwartz topology after smoothing. Finally the radii tend to zero.
This order permits meshes with no shape condition and distributions
of arbitrarily high order.
-/

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff SchwartzMap Convolution
open OMA.S_mo_60234

noncomputable section
namespace FiniteSections

variable {d n m : ℕ} {p q C : ℝ≥0∞} {v : 𝓢'(E d, ℂ)}
  {x y : E d} {f g : E d → ℂ} {P : Grid d n} {Q : Grid d m}

lemma rad_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma rad_le (n : ℕ) : radius n ≤ 1 := by
  exact div_le_self zero_le_one (by simp)

lemma rad_lim : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma grids (d : ℕ) : Nonempty (∀ n, Grid d n) := by
  classical
  suffices ∀ n, Nonempty (Grid d n) from ⟨fun n => Classical.choice (this n)⟩
  intro n
  let B := closedBall (0 : E d) n
  have hc : IsCompact B := isCompact_closedBall _ _
  let r := radius n / 2
  have hr : 0 < r := half_pos (rad_pos n)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => ball x r) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, mem_ball_self hr⟩)
  let e := Fintype.equivFin t
  let U (i : Fin (Fintype.card t)) := B ∩ ball (e.symm i).val r
  have hm (i) : MeasurableSet (U i) := hc.measurableSet.inter measurableSet_ball
  refine ⟨⟨_, disjointed U, ?_, disjoint_disjointed U, ?_, ?_⟩⟩
  · intro i
    exact disjointedRec (fun _ _ h => MeasurableSet.diff h (hm _)) (hm i)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => ?_
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨e ⟨z,hz⟩, hx, by simpa using h⟩
  · intro i x hx y hy
    have h₁ := mem_ball.1 (disjointed_subset U i hx).2
    have h₂ := mem_ball.1 (disjointed_subset U i hy).2
    exact (dist_triangle_right x y (e.symm i).val).trans
      ((add_le_add h₁.le h₂.le).trans_eq (add_halves _))

lemma inside (P : Grid d n) (i : Fin P.count) : P.cell i ⊆ closedBall 0 n :=
  P.cover ▸ subset_iUnion P.cell i

lemma cell_ne_top (P : Grid d n) (i : Fin P.count) : volume (P.cell i) ≠ ⊤ :=
  measure_ne_top_of_subset (inside P i) measure_closedBall_lt_top.ne

lemma step_eq (a : Fin P.count → ℂ) {i} (hx : x ∈ P.cell i) : step P a x = a i := by
  unfold step
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ h
    exact indicator_of_notMem (fun hj => disjoint_left.1 (P.separate h) hj hx) _
  · simp

lemma step_zero (P : Grid d n) (a : Fin P.count → ℂ) (hx : x ∉ closedBall 0 n) :
    step P a x = 0 :=
  Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun h => hx (inside P i h)) _)

lemma step_meas (P : Grid d n) (a : Fin P.count → ℂ) : Measurable (step P a) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (P.measurable i))

lemma step_int (P : Grid d n) (a : Fin P.count → ℂ) : Integrable (step P a) volume :=
  integrable_finsetSum _ fun i _ =>
    (integrable_indicator_iff (P.measurable i)).2 (integrableOn_const (cell_ne_top P i))

def means (P : Grid d n) (f : E d → ℂ) (i : Fin P.count) := ⨍ x in P.cell i, f x

def avg (P : Grid d n) (f : E d → ℂ) := step P (means P f)

lemma ae_nondegenerate (P : Grid d n) :
    ∀ᵐ x ∂volume, ∀ i, x ∈ P.cell i → volume (P.cell i) ≠ 0 := by
  rw [ae_all_iff]
  intro i
  by_cases h : volume (P.cell i) = 0
  · have ha : ∀ᵐ x ∂volume, x ∉ P.cell i := by simpa [ae_iff] using h
    filter_upwards [ha] with x hx h' using (hx h').elim
  · exact Eventually.of_forall (fun _ _ => h)

lemma cell_int (P : Grid d n) (hf : Continuous f) (i : Fin P.count) :
    IntegrableOn f (P.cell i) volume :=
  (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 n)).mono_set (inside P i)

lemma mean_ball (P : Grid d n) (hf : Continuous f) (i : Fin P.count)
    (hi : volume (P.cell i) ≠ 0) (z : ℂ) (r : ℝ)
    (hb : ∀ x ∈ P.cell i, dist (f x) z ≤ r) : dist (means P f i) z ≤ r :=
  mem_closedBall.1 ((convex_closedBall z r).set_average_mem isClosed_closedBall hi
    (cell_ne_top P i) ((ae_restrict_mem (P.measurable i)).mono fun y hy =>
      mem_closedBall.2 (hb y hy)) (cell_int P hf i))

lemma avg_lim (G : ∀ j, Grid d j) (hf : Continuous f) :
    ∀ᵐ x ∂volume, Tendsto (fun j => avg (G j) f x) atTop (𝓝 (f x)) := by
  filter_upwards [ae_all_iff.2 (fun j => ae_nondegenerate (G j))] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x))
    (ε/2) (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖),
    rad_lim.eventually (gt_mem_nhds hδ)] with j hj hr
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show x ∈ ⋃ i, (G j).cell i by
    rw [(G j).cover, mem_closedBall, dist_zero_right]; exact hj)
  rw [avg, step_eq _ hi]
  exact (mean_ball (G j) hf i (hx j i hi) (f x) (ε/2) fun y hy =>
    (h ((G j).small i y hy x hi |>.trans_lt hr)).le).trans_lt (half_lt_self hε)

lemma fatou {F : ℕ → E d → ℂ} (hF : ∀ j, Measurable (F j))
    (h : ∀ᵐ x ∂volume, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hle : ∀ᶠ j in atTop, eLpNorm (F j) q volume ≤ C) :
    eLpNorm f q volume ≤ C :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => (hF j).aestronglyMeasurable) f h).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) hle))

lemma step_mem (P : Grid d n) (a : Fin P.count → ℂ) (p : ℝ≥0∞) :
    MemLp (step P a) p volume :=
  memLp_finsetSum _ (fun i _ => memLp_indicator_const _ (P.measurable i) _
    (.inr (cell_ne_top P i)))

lemma convex_power {r : ℝ} (hr : 1 ≤ r) : ConvexOn ℝ univ (fun z : ℂ => ‖z‖ ^ r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _) (convexOn_univ_norm.2
    (mem_univ x) (mem_univ y) ha hb hab) (zero_le_one.trans hr)).trans
    ((convexOn_rpow hr).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

lemma cont_power {r : ℝ} (hr : 1 ≤ r) : Continuous (fun z : ℂ => ‖z‖ ^ r) :=
  continuous_norm.rpow_const (fun _ => .inr (zero_le_one.trans hr))

lemma power_integral (hf : MemLp f p volume) (hp : 1 ≤ p) (ht : p ≠ ⊤) :
    eLpNorm f p volume =
    ENNReal.ofReal (∫ x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_rpow h0 ht)
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]

lemma avg_top (P : Grid d n) (hf : Continuous f) :
    eLpNorm (avg P f) ⊤ volume ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
  by_cases ht : eLpNormEssSup f volume = ⊤
  · exact le_top.trans_eq ht.symm
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_nondegenerate P] with x hx
  by_cases h : x ∈ closedBall 0 n
  · rw [← P.cover] at h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [avg, step_eq _ hi, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal_le
      (a := eLpNormEssSup f volume))
    rw [← dist_zero_right]
    apply mem_closedBall.1
    apply (convex_closedBall (0:ℂ) _).set_average_mem isClosed_closedBall (hx i hi)
      (cell_ne_top P i) _ (cell_int P hf i)
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    simpa [mem_closedBall] using ENNReal.toReal_mono ht hy
  · rw [avg, step_zero _ _ h, enorm_zero]
    exact bot_le

lemma avg_contract (P : Grid d n) (hf : Continuous f) (hp : 1 ≤ p) :
    eLpNorm (avg P f) p volume ≤ eLpNorm f p volume := by
  by_cases ht : p = ⊤
  · subst p; exact avg_top P hf
  by_cases h : eLpNorm f p volume = ⊤
  · exact le_top.trans_eq h.symm
  have hm : MemLp f p volume := ⟨hf.aestronglyMeasurable, lt_top_iff_ne_top.2 h⟩
  have h₀ := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hv : MemLp (avg P f) p volume := step_mem P _ _
  rw [power_integral hv hp ht, power_integral hm hp ht]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  have hu := hm.integrable_norm_rpow h₀ ht
  have hw := hv.integrable_norm_rpow h₀ ht
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ i, P.cell i) hu
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _))
  have hz : ∀ x ∉ ⋃ i, P.cell i, ‖avg P f x‖ ^ p.toReal = 0 := by
    rw [P.cover]
    intro x hx
    rw [avg, step_zero P _ hx, norm_zero, Real.zero_rpow (by linarith)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype P.measurable P.separate (fun _ => hw.integrableOn),
    integral_iUnion_fintype P.measurable P.separate (fun _ => hu.integrableOn)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hμ : volume (P.cell i) = 0
  · simp [Measure.restrict_eq_zero.2 hμ]
  rw [setIntegral_congr_fun (g := fun _ => ‖means P f i‖ ^ p.toReal)
    (P.measurable i) (fun x hx => by rw [avg, step_eq _ hx]), setIntegral_const]
  have ha := (convex_power hr).map_set_average_le (cont_power hr).continuousOn isClosed_univ
    hμ (cell_ne_top P i) (Eventually.of_forall fun _ => mem_univ _) (cell_int P hf i)
    hu.integrableOn
  rw [setAverage_eq volume (fun x => ‖f x‖ ^ p.toReal), smul_eq_mul] at ha
  rw [smul_eq_mul]
  exact (le_inv_mul_iff₀ (ENNReal.toReal_pos hμ (cell_ne_top P i))).1 ha

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def K (d k : ℕ) := (bump d k).normed volume

def smooth (k : ℕ) (u : E d → F) :=
  u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip, volume] K d k

lemma K_smooth (d k : ℕ) : ContDiff ℝ ∞ (K d k) :=
  (bump d k).contDiff_normed

lemma K_cc (d k : ℕ) : HasCompactSupport (K d k) :=
  (bump d k).hasCompactSupport_normed

lemma K_int (d k : ℕ) : Integrable (K d k) volume :=
  (K_smooth d k).continuous.integrable_of_hasCompactSupport (K_cc d k)

lemma K_pos (k : ℕ) (x : E d) : 0 ≤ K d k x := (bump d k).nonneg_normed x

lemma K_mass (d k : ℕ) : ∫ x, K d k x = 1 := (bump d k).integral_normed

lemma smooth_eq (k : ℕ) (u : E d → F) (x : E d) :
    smooth k u x = ∫ y, K d k (x-y) • u y := rfl

lemma smooth_swap (k : ℕ) (u : E d → F) (x : E d) :
    smooth k u x = ∫ y, K d k y • u (x-y) := by
  unfold smooth
  rw [convolution_flip]
  rfl

lemma smooth_int (k : ℕ) {u : E d → F} (hu : Integrable u volume) (x : E d) :
    Integrable (fun y => K d k (x-y) • u y) volume :=
  ((K_cc d k).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
    hu.locallyIntegrable (K_smooth d k).continuous x).integrable

lemma smooth_jensen (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (hf : Integrable f volume)
    (hf' : Integrable (fun y => ‖f y‖ ^ r) volume) (x : E d) :
    ‖smooth k f x‖ ^ r ≤ smooth k (fun y => ‖f y‖ ^ r) x := by
  let w (y : E d) : ℝ≥0 := ⟨K d k (x-y), K_pos k _⟩
  have hw : Measurable w :=
    ((K_smooth d k).continuous.comp (continuous_const.sub continuous_id)).measurable.subtype_mk
  let μ := volume.withDensity (fun y => (w y : ℝ≥0∞))
  have : IsProbabilityMeasure μ := by
    constructor
    change volume.withDensity (fun y => (w y : ℝ≥0∞)) _ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi := (K_int d k).comp_sub_left x
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun y => K_pos k (x-y))
    rw [integral_sub_left_eq_self, K_mass, ENNReal.ofReal_one] at he
    have heq : (fun y => (w y : ℝ≥0∞)) = fun y => ENNReal.ofReal (K d k (x-y)) :=
      funext fun y => ENNReal.ofReal_coe_nnreal.symm
    rw [heq]
    exact he.symm
  have h₁ : Integrable f μ :=
    (integrable_withDensity_iff_integrable_coe_smul hw).2 (smooth_int k hf x)
  have h₂ : Integrable ((fun z : ℂ => ‖z‖ ^ r) ∘ f) μ :=
    (integrable_withDensity_iff_integrable_coe_smul hw).2 (smooth_int k hf' x)
  have h := (convex_power hr).map_integral_le (cont_power hr).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) h₁ h₂
  unfold μ at h
  rw [integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw] at h
  exact h

def collect (P : Grid d n) (k : ℕ) (a : Fin P.count → ℂ) : 𝓢(E d, ℂ) :=
  ∑ i, a i • column P k i

lemma column_eq (P : Grid d n) (k : ℕ) (i : Fin P.count) (x : E d) :
    column P k i x = smooth k ((P.cell i).indicator (fun _ => (1 : ℂ))) x := rfl

lemma collect_eq (P : Grid d n) (k : ℕ) (a : Fin P.count → ℂ) :
    ⇑(collect P k a) = smooth k (step P a) := by
  funext x
  rw [collect, sum_apply, smooth_eq]
  have hi (i : Fin P.count) : Integrable ((P.cell i).indicator (fun _ => a i)) volume :=
    (integrable_indicator_iff (P.measurable i)).2 (integrableOn_const (cell_ne_top P i))
  simp only [step, Finset.smul_sum, smul_apply, column_eq, smooth_eq,
    integral_finsetSum _ (fun i _ => smooth_int k (hi i) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_comm]
  by_cases h : y ∈ P.cell i <;> simp [h]

lemma collect_contract (P : Grid d n) (k : ℕ) (a : Fin P.count → ℂ)
    (hp : 1 ≤ p) (ht : p ≠ ⊤) :
    eLpNorm (collect P k a) p volume ≤ eLpNorm (step P a) p volume := by
  let u := step P a
  let h (y : E d) := ‖u y‖ ^ p.toReal
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hu := step_mem P a p
  have hi : Integrable h volume := hu.integrable_norm_rpow h0 ht
  have hu' := (collect P k a).memLp p volume
  rw [power_integral hu' hp ht, power_integral hu hp ht]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
  have he : ∫ y, smooth k h y = ∫ y, h y := by
    rw [smooth, integral_convolution L hi (K_int d k), K_mass]
    change (1:ℝ) • (∫ y, h y) = _
    exact one_smul _ _
  refine le_trans ?_ he.le
  refine integral_mono (hu'.integrable_norm_rpow h0 ht)
    (hi.integrable_convolution L (K_int d k)) (fun x => ?_)
  rw [collect_eq]
  exact smooth_jensen k hr (step_int P a) hi x

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma moment (f : 𝓢(E d, F)) (m n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, (1 + ‖x‖)^m * ‖iteratedFDeriv ℝ n f x‖ ≤ B := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m,n))
    (le_refl m) (le_refl n) f
  exact ⟨_, le_trans (by positivity) (h 0), h⟩

lemma weights (m : ℕ) (h : dist y x ≤ 1) :
    (1+‖x‖)^m ≤ 2^m * (1+‖y‖)^m := by
  rw [← mul_pow]
  have he := dist_triangle x y 0
  rw [dist_zero_right, dist_zero_right, dist_comm x y] at he
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg y]) _

lemma jet_lip (f : 𝓢(E d, F)) (m n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, dist y x ≤ 1 →
      (1+‖x‖)^m * ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f x‖ ≤ B * dist y x := by
  obtain ⟨A,hA,ha⟩ := moment f m (n+1)
  refine ⟨2^m * A, by positivity, fun x y h => ?_⟩
  let w := (1+‖x‖)^m
  have hw : 0 < w := by unfold w; positivity
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (f.smooth (↑(n+1:ℕ))).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have hb (z) (hz : z ∈ closedBall x 1) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) z‖ ≤ (2^m*A)/w := by
    rw [le_div_iff₀ hw, mul_comm, norm_fderiv_iteratedFDeriv]
    refine le_trans (mul_le_mul_of_nonneg_right (weights m (mem_closedBall.1 hz))
      (norm_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha z) (by positivity)
  have hh := (convex_closedBall x (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hb (mem_closedBall_self zero_le_one) (mem_closedBall.2 h)
  rw [dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hh hw.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hw.ne']

lemma value_lip (f : 𝓢(E d, F)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, dist y x ≤ 1 →
      (1+‖x‖)^m * dist (f y) (f x) ≤ B * dist y x := by
  obtain ⟨B,hB,h⟩ := jet_lip f m 0
  refine ⟨B,hB,fun x y hy => ?_⟩
  have hh := h x y hy
  rw [dist_eq_norm]
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] using hh

lemma conv_test {α : Type} {l : Filter α} {u : α → 𝓢(E d, ℂ)} {g : 𝓢(E d, ℂ)}
    (h : ∀ m n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x,
      ‖x‖^m * ‖iteratedFDeriv ℝ n (⇑(u i) - ⇑g) x‖ ≤ ε) :
    Tendsto u l (𝓝 g) := by
  rw [(schwartz_withSeminorms ℂ (E d) ℂ).tendsto_nhds]
  rintro ⟨m,n⟩ ε hε
  filter_upwards [h m n (ε/2) (half_pos hε)] with i hi
  exact (SchwartzMap.seminorm_le_bound ℂ m n (u i - g) (half_pos hε).le hi).trans_lt
    (half_lt_self hε)

lemma shift_zero (f : 𝓢(E d, ℂ)) :
    Tendsto (fun z => SchwartzMap.compSubConstCLM ℂ z f) (𝓝 (0 : E d)) (𝓝 f) := by
  refine conv_test fun m n ε hε => ?_
  obtain ⟨B,hB,h⟩ := jet_lip f m n
  have hc : Continuous (fun z : E d => B * ‖z‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show B * ‖(0 : E d)‖ < ε by
    simpa using hε)), ball_mem_nhds (0 : E d) zero_lt_one] with z hz hz' x
  rw [iteratedFDeriv_sub ((SchwartzMap.compSubConstCLM ℂ z f).smooth n) (f.smooth n),
    Pi.sub_apply]
  have he : dist (x-z) x = ‖z‖ := by simp
  have hi : dist (x-z) x ≤ 1 := he.le.trans (by simpa [mem_ball] using (mem_ball.1 hz').le)
  have hh := h x (x-z) hi
  rw [he] at hh
  change ‖x‖^m * ‖iteratedFDeriv ℝ n (fun y => f (y-z)) x - _‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x)
    (le_add_of_nonneg_left zero_le_one) m) (norm_nonneg _)).trans (hh.trans hz.le)

lemma act_cont (v : 𝓢'(E d, ℂ)) (f : 𝓢(E d, ℂ)) : Continuous (act v f) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
  rw [continuous_iff_continuousAt]
  intro x
  have h : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub_const x
  have ht := (shift_zero (SchwartzMap.compSubConstCLM ℂ x g)).comp h
  simp only [Function.comp_def, SchwartzMap.compSubConstCLM_comp, add_sub_cancel] at ht
  exact (v.continuous.tendsto _).comp ht

/-- Weighted uniform errors of the grid projection. The boundary of
each cell is irrelevant. No estimate for its volume is used. -/
lemma cell_error (f : 𝓢(E d, ℂ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {j} (P : Grid d j), ∀ᵐ x ∂volume,
      (1+‖x‖)^m * ‖(avg P f - ⇑f) x‖ ≤ B * radius j := by
  obtain ⟨A,hA,ha⟩ := moment f (m+1) 0
  obtain ⟨L,hL,hl⟩ := value_lip f m
  refine ⟨max A L, le_max_of_le_left hA, fun {j} P => ?_⟩
  filter_upwards [ae_nondegenerate P] with x hx
  by_cases h : x ∈ closedBall 0 j
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (P.cover.symm ▸ h : x ∈ ⋃ i, P.cell i)
    rw [Pi.sub_apply, avg, step_eq _ hi, ← dist_eq_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A L) (rad_pos j).le)
    rw [← le_div_iff₀' (by positivity : 0 < (1+‖x‖)^m)]
    apply mean_ball P f.continuous i (hx i hi)
    intro y hy
    rw [le_div_iff₀' (by positivity)]
    have hd := P.small i y hy x hi
    exact (hl x y (hd.trans (rad_le j))).trans (mul_le_mul_of_nonneg_left hd hL)
  · rw [Pi.sub_apply, avg, step_zero P _ h, zero_sub, norm_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A L) (rad_pos j).le)
    have hx' : (j:ℝ) < ‖x‖ := by simpa [mem_closedBall] using h
    have hh := ha x
    rw [norm_iteratedFDeriv_zero, pow_succ, mul_right_comm] at hh
    rw [radius, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (j:ℝ)+1 ≤ 1+‖x‖)
      (by positivity)) hh

lemma conv_weights (m : ℕ) (x y : E d) :
    ‖x‖^m ≤ (1+‖y‖)^m * (1+‖x-y‖)^m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]

lemma weighted_jet {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (L : ℂ →L[ℝ] G →L[ℝ] H) {g : E d → G}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (m r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : E d → ℂ), Integrable u volume → ∀ b : ℝ, 0 ≤ b →
    (∀ᵐ y ∂volume, (1+‖y‖)^m * ‖u y‖ ≤ b) →
    ∀ x, ‖x‖^m * ‖iteratedFDeriv ℝ r (u ⋆[L, volume] g) x‖ ≤ A * b := by
  induction r generalizing G H with
  | zero =>
    let w (z : E d) := (1+‖z‖)^m * ‖g z‖
    have hw : Integrable w volume :=
      Continuous.integrable_of_hasCompactSupport
        (((continuous_const.add continuous_norm).pow m).mul hg.continuous.norm)
        (hc.norm.mul_left (f := fun z => (1+‖z‖)^m))
    have hw' : 0 ≤ ∫ z, w z := integral_nonneg (fun z => by unfold w; positivity)
    refine ⟨‖L‖ * ∫ z, w z, by positivity, fun u hu b hb he x => ?_⟩
    rw [norm_iteratedFDeriv_zero, convolution_def, ← Real.norm_of_nonneg
      (show 0 ≤ ‖x‖^m by positivity), ← norm_smul, ← integral_smul]
    refine le_trans (norm_integral_le_of_norm_le
      ((hw.comp_sub_left x).const_mul (‖L‖ * b)) ?_) ?_
    rotate_left
    · rw [integral_const_mul, integral_sub_left_eq_self, mul_right_comm]
    filter_upwards [he] with y hy
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((1+‖y‖)^m * (1+‖x-y‖)^m) * (‖L‖ * ‖u y‖ * ‖g (x-y)‖) :=
        mul_le_mul (conv_weights m x y) (L.le_opNorm₂ _ _) (norm_nonneg _) (by positivity)
      _ = ‖L‖ * ((1+‖y‖)^m * ‖u y‖) * w (x-y) := by unfold w; ring
      _ ≤ ‖L‖ * b * w (x-y) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (norm_nonneg L))
          (by unfold w; positivity)
  | succ r ih =>
    obtain ⟨A,hA,ha⟩ := ih (L.precompR (E d)) (hg.fderiv_right (m := ∞) (by simp))
      (hc.fderiv ℝ)
    refine ⟨A,hA,fun u hu b hb he x => ?_⟩
    have hd : fderiv ℝ (u ⋆[L, volume] g) =
        u ⋆[L.precompR (E d), volume] fderiv ℝ g :=
      funext fun y => (hc.hasFDerivAt_convolution_right L hu.locallyIntegrable
        (hg.of_le (by simp)) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    exact ha u hu b hb he x

def polish (k : ℕ) (f : 𝓢(E d, ℂ)) : 𝓢(E d, ℂ) where
  toFun := smooth k f
  smooth' := (K_cc d k).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip f.continuous.locallyIntegrable (K_smooth d k)
  decay' m r := by
    obtain ⟨A,_,ha⟩ := weighted_jet (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
      (K_smooth d k) (K_cc d k) m r
    obtain ⟨B,hB,hb⟩ := moment f m 0
    refine ⟨A*B,ha f f.integrable B hB (Eventually.of_forall fun y => ?_)⟩
    simpa only [norm_iteratedFDeriv_zero] using hb y

lemma mesh_lim (G : ∀ n, Grid d n) (k : ℕ) (f : 𝓢(E d, ℂ)) :
    Tendsto (fun j => collect (G j) k (means (G j) f)) atTop (𝓝 (polish k f)) := by
  refine conv_test fun m r ε hε => ?_
  obtain ⟨A,hA,ha⟩ := weighted_jet (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    (K_smooth d k) (K_cc d k) m r
  obtain ⟨B,hB,hb⟩ := cell_error f m
  have ht : Tendsto (fun j => A * (B * radius j)) atTop (𝓝 0) := by
    simpa using (rad_lim.const_mul B).const_mul A
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj x
  have hu : Integrable (avg (G j) f) volume := step_int (G j) _
  have he : ⇑(collect (G j) k (means (G j) f)) - ⇑(polish k f) =
      smooth k (avg (G j) f - ⇑f) := by
    rw [collect_eq]
    funext y
    change smooth k (avg (G j) f) y - smooth k f y = _
    simp only [smooth_eq, Pi.sub_apply, smul_sub]
    exact (integral_sub (smooth_int k hu y) (smooth_int k f.integrable y)).symm
  rw [he]
  exact (ha _ (hu.sub f.integrable) _ (mul_nonneg hB (rad_pos j).le) (hb (G j)) x).trans hj.le

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma df_smooth (k : ℕ) (f : 𝓢(E d, F)) :
    fderiv ℝ (smooth k f) = smooth k (fderiv ℝ f) := by
  let D := SchwartzMap.fderivCLM ℝ (E d) F f
  let C := SchwartzMap.seminorm ℝ 0 0 D
  let u (x y : E d) := K d k y • f (x-y)
  let du (x y : E d) := K d k y • D (x-y)
  have hu (x : E d) : Integrable (u x) volume := by
    exact ((K_cc d k).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
      f.continuous.locallyIntegrable (K_smooth d k).continuous x).integrable_swap
  have hd (x : E d) : Integrable (du x) volume := by
    exact ((K_cc d k).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ (E := E d →L[ℝ] F)).flip
      D.continuous.locallyIntegrable (K_smooth d k).continuous x).integrable_swap
  have he (y x : E d) : HasFDerivAt (fun z => u z y) (du x y) x := by
    have hf : Differentiable ℝ (fun z => f (z-y)) :=
      f.differentiable.comp (differentiable_id.sub (differentiable_const _))
    have h := (hf x).hasFDerivAt
    rw [fderiv_comp_sub] at h
    exact h.const_smul (K d k y)
  have hb (y x : E d) : ‖du x y‖ ≤ K d k y * C := by
    rw [show du x y = K d k y • D (x-y) from rfl, norm_smul,
      Real.norm_of_nonneg (K_pos k y)]
    exact mul_le_mul_of_nonneg_left (D.norm_le_seminorm ℝ _) (K_pos k y)
  have hfun : smooth k f = fun x => ∫ y, u x y := funext fun x => smooth_swap k _ x
  funext x
  rw [hfun, smooth_swap]
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := u) (F' := du)
    (μ := volume) (s := univ) univ_mem
    (Eventually.of_forall fun z => (hu z).aestronglyMeasurable) (hu x)
    (hd x).aestronglyMeasurable (Eventually.of_forall fun y z _ => hb y z)
    ((K_int d k).mul_const C) (Eventually.of_forall fun y z _ => he y z)).fderiv

variable [CompleteSpace F]

lemma smooth_err (f : 𝓢(E d, F)) (m r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k (x : E d),
    ‖x‖^m * ‖iteratedFDeriv ℝ r (smooth k f - ⇑f) x‖ ≤ B * radius k := by
  induction r generalizing F with
  | zero =>
    obtain ⟨B,hB,hb⟩ := value_lip f m
    refine ⟨B,hB,fun k x => ?_⟩
    have hi : Integrable (fun y => K d k y • f (x-y)) volume :=
      ((K_cc d k).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
        f.continuous.locallyIntegrable (K_smooth d k).continuous x).integrable_swap
    have hj : Integrable (fun y => K d k y • f x) volume := (K_int d k).smul_const _
    have h : smooth k f x - f x = ∫ y, K d k y • (f (x-y) - f x) := by
      simp only [smul_sub]
      rw [integral_sub hi hj, integral_smul_const, K_mass, one_smul, smooth_swap]
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, h, ← Real.norm_of_nonneg
      (show 0 ≤ ‖x‖^m by positivity), ← norm_smul, ← integral_smul]
    refine (norm_integral_le_of_norm_le ((K_int d k).mul_const (B * radius k)) ?_).trans ?_
    rotate_left
    · rw [integral_mul_const, K_mass, one_mul]
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (K_pos k y),
      Real.norm_of_nonneg (show 0 ≤ ‖x‖^m by positivity), mul_left_comm]
    by_cases hy : K d k y = 0
    · simp [hy]
    have hy' : y ∈ ball (0:E d) (radius k) := by
      change y ∈ Function.support ((bump d k).normed volume) at hy
      rw [ContDiffBump.support_normed_eq] at hy
      exact hy
    have ht : dist (x-y) x ≤ radius k := by simpa using (mem_ball.1 hy').le
    have hh := hb x (x-y) (ht.trans (rad_le k))
    rw [dist_eq_norm (f (x-y))] at hh
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) m)
      (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left ht hB))) (K_pos k y)
  | succ r ih =>
    obtain ⟨B,hB,hb⟩ := ih (SchwartzMap.fderivCLM ℝ (E d) F f)
    refine ⟨B,hB,fun k x => ?_⟩
    have hs : ContDiff ℝ ∞ (smooth k f) :=
      (K_cc d k).contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip f.continuous.locallyIntegrable (K_smooth d k)
    have h : fderiv ℝ (smooth k f - ⇑f) = smooth k (fderiv ℝ f) - fderiv ℝ f := by
      rw [← df_smooth k f]
      funext z
      exact fderiv_sub (hs.differentiable (by simp) z) (f.differentiable z)
    rw [← norm_iteratedFDeriv_fderiv, h]
    exact hb k x

lemma polish_lim (f : 𝓢(E d, ℂ)) : Tendsto (fun k => polish k f) atTop (𝓝 f) := by
  refine conv_test fun m r ε hε => ?_
  obtain ⟨B,_,hb⟩ := smooth_err f m r
  have ht : Tendsto (fun k => B * radius k) atTop (𝓝 0) := by simpa using rad_lim.const_mul B
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x
  exact (hb k x).trans hk.le

lemma act_limit {u : ℕ → 𝓢(E d, ℂ)} {g : 𝓢(E d, ℂ)}
    (hu : Tendsto u atTop (𝓝 g)) (h : ∀ᶠ j in atTop, eLpNorm (act v (u j)) q volume ≤ C) :
    eLpNorm (act v g) q volume ≤ C := by
  refine fatou (fun j => (act_cont v (u j)).measurable) (Eventually.of_forall fun z => ?_) h
  have h₀ := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ (M := E d)) (F := ℂ)).continuous
  have h₁ := (SchwartzMap.compSubConstCLM ℂ z (F := ℂ)).continuous
  exact (v.continuous.tendsto _).comp ((h₁.tendsto _).comp ((h₀.tendsto _).comp hu))

lemma entry_eq (v : 𝓢'(E d, ℂ)) (k : ℕ) (P : Grid d n) (Q : Grid d m)
    (a : Fin P.count → ℂ) (j : Fin Q.count) :
    ∑ i, entry v k P Q j i * a i = means Q (act v (collect P k a)) j := by
  have he (x : E d) :
      act v (collect P k a) x = ∑ i, act v (column P k i) x * a i := by
    simp only [collect, act, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hi (i : Fin P.count) :
      IntegrableOn (fun x => act v (column P k i) x * a i) (Q.cell j) volume :=
    cell_int Q ((act_cont v (column P k i)).mul continuous_const) j
  rw [means, setAverage_eq, show act v (collect P k a) = _ from funext he,
    integral_finsetSum _ (fun i _ => hi i), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [entry, setAverage_eq, integral_mul_const, smul_mul_assoc]

lemma block_eq (v : 𝓢'(E d, ℂ)) (k : ℕ) (P : Grid d n) (Q : Grid d m) :
    matrixBound v p q C k P Q ↔ ∀ a : Fin P.count → ℂ,
      eLpNorm (avg Q (act v (collect P k a))) q volume ≤ C * eLpNorm (step P a) p volume := by
  simp only [matrixBound, entry_eq, avg]

lemma criterion (G : ∀ n, Grid d n) (v : 𝓢'(E d, ℂ)) (hp : 1 ≤ p) (hpq : p < q) (N : ℕ) :
    (∀ f : 𝓢(E d, ℂ), eLpNorm (act v f) q volume ≤ C * eLpNorm f p volume) ↔
      ∀ k ≥ N, ∀ n ≥ N, ∀ m ≥ N, matrixBound v p q C k (G n) (G m) := by
  constructor
  · intro h k _ n _ m _
    rw [block_eq]
    intro a
    refine (avg_contract (G m) (act_cont v _) (hp.trans hpq.le)).trans ((h _).trans ?_)
    exact mul_le_mul_right (collect_contract (G n) k a hp (ne_top_of_lt hpq)) C
  · intro h f
    refine act_limit (polish_lim f) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    refine act_limit (mesh_lim G k f) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    let a := means (G n) f
    have hu := act_cont v (collect (G n) k a)
    refine fatou (fun m => step_meas (G m) _) (avg_lim G hu) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((block_eq _ _ _ _).1 (h k hk n hn m hm) a).trans
      (mul_le_mul_right (avg_contract (G n) f.continuous hp) C)

end FiniteSections
end

open FiniteSections

theorem OMA.solution : type_of% @OMA.S_mo_60234.main := by
  intro d
  exact ⟨grids d, fun G v _ _ _ hp hpq _ N => criterion G v hp hpq N⟩

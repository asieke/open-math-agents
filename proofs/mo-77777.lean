import OMAStatements.S_mo_77777

/-!
The inverse transform also gives a uniformly controlled series when
real powers are badly behaved at the endpoints. Refining the grid only
requires monotonicity. For the local failure of monotonicity in n, we
use dominated convergence in the two shape parameters.
-/

open OMA.S_mo_77777 MeasureTheory Set Filter Topology
namespace ShapeIteration
noncomputable section

private abbrev U := Icc (0 : ℝ) 1

private lemma reflU {x : ℝ} (hx : x ∈ U) : 1-x ∈ U :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

private lemma powU {x p : ℝ} (hx : x ∈ U) (hp : 0 ≤ p) : x^p ∈ U :=
  ⟨Real.rpow_nonneg hx.1 p,Real.rpow_le_one hx.1 hx.2 hp⟩

variable {a b : ℝ}

private lemma fU (ha : 0 < a) (hb : 0 < b) : MapsTo (F a b) U U :=
  fun _ hx => reflU (powU (reflU (powU hx ha.le)) hb.le)

private lemma qU (ha : 0 < a) (hb : 0 < b) : MapsTo (Q a b) U U :=
  fun _ hx => powU (reflU (powU (reflU hx) (inv_nonneg.mpr hb.le))) (inv_nonneg.mpr ha.le)

private lemma fm (ha : 0 < a) (hb : 0 < b) : MonotoneOn (F a b) U := by
  intro x hx y hy hxy
  exact sub_le_sub_left (Real.rpow_le_rpow (reflU (powU hy ha.le)).1
    (sub_le_sub_left (Real.rpow_le_rpow hx.1 hxy ha.le) _) hb.le) _

private lemma qm (ha : 0 < a) (hb : 0 < b) : MonotoneOn (Q a b) U := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (reflU (powU (reflU hx) (inv_nonneg.mpr hb.le))).1
    (sub_le_sub_left (Real.rpow_le_rpow (reflU hy).1 (sub_le_sub_left hxy _)
      (inv_nonneg.mpr hb.le)) _) (inv_nonneg.mpr ha.le)

private lemma qc (ha : 0 < a) (hb : 0 < b) : Continuous (Q a b) :=
  (continuous_const.sub ((continuous_const.sub continuous_id).rpow_const
    (fun _ => Or.inr (inv_nonneg.mpr hb.le)))).rpow_const (fun _ => Or.inr (inv_nonneg.mpr ha.le))

private lemma q_zero (ha : 0 < a) (b : ℝ) (n : ℕ) : (Q a b)^[n] 0 = 0 := by
  exact Function.iterate_fixed (f := Q a b) (by simp [Q,Real.zero_rpow (inv_ne_zero ha.ne')]) n

private lemma galois (ha : 0 < a) (hb : 0 < b) {u x : ℝ}
    (hu : u ∈ U) (hx : x ∈ U) : Q a b u ≤ x ↔ u ≤ F a b x := by
  have h₁ : F a b (Q a b u) = u := by
    unfold F Q
    rw [Real.rpow_inv_rpow (reflU (powU (reflU hu) (inv_nonneg.mpr hb.le))).1 ha.ne',
      sub_sub_cancel, Real.rpow_inv_rpow (reflU hu).1 hb.ne', sub_sub_cancel]
  have h₂ : Q a b (F a b x) = x := by
    unfold F Q
    rw [sub_sub_cancel, Real.rpow_rpow_inv (reflU (powU hx ha.le)).1 hb.ne',
      sub_sub_cancel, Real.rpow_rpow_inv hx.1 ha.ne']
  constructor
  · intro h
    exact h₁ ▸ fm ha hb (qU ha hb hu) hx h
  · intro h
    exact h₂ ▸ qm ha hb hu (fU ha hb hx) h

private lemma iter_galois (ha : 0 < a) (hb : 0 < b) {u x : ℝ}
    (hu : u ∈ U) (hx : x ∈ U) (n : ℕ) :
    (Q a b)^[n] u ≤ x ↔ u ≤ (F a b)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply (F a b),
      galois ha hb ((qU ha hb).iterate n hu) hx, ih (fU ha hb hx)]

private lemma prob (ha : 0 < a) (hb : 0 < b) (n : ℕ) : IsProbabilityMeasure (law a b n) := by
  have : IsProbabilityMeasure (volume.restrict U) := by
    constructor
    simp [U,Real.volume_Icc]
  exact Measure.isProbabilityMeasure_map ((qc ha hb).iterate n).measurable.aemeasurable

private lemma cdf (ha : 0 < a) (hb : 0 < b) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    (law a b n).real (Iic x) = (F a b)^[n] x := by
  have ht := (fU ha hb).iterate n hx
  have he : ((Q a b)^[n] ⁻¹' Iic x) ∩ U = Icc 0 ((F a b)^[n] x) := by
    ext u
    constructor
    · rintro ⟨h,hu⟩
      exact ⟨hu.1,(iter_galois ha hb hu hx n).mp h⟩
    · rintro ⟨hl,hr⟩
      have hu : u ∈ U := ⟨hl,hr.trans ht.2⟩
      exact ⟨(iter_galois ha hb hu hx n).mpr hr,hu⟩
  rw [law,measureReal_def,Measure.map_apply ((qc ha hb).iterate n).measurable measurableSet_Iic,
    Measure.restrict_apply' (show MeasurableSet U from measurableSet_Icc),he,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal ht.1]

private lemma as_moment (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    (∫ x, x^p ∂law a b n) = moment a b n p := by
  rw [law,integral_map (f := fun x : ℝ => x^p) ((qc ha hb).iterate n).measurable.aemeasurable
    ((continuous_id.pow p).aestronglyMeasurable),integral_Icc_eq_integral_Ioc,
    moment,intervalIntegral.integral_of_le zero_le_one]

private lemma testU (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    MapsTo (fun u => ((Q a b)^[n] u)^p) U U := by
  intro u hu
  have h := (qU ha hb).iterate n hu
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

private lemma test_mono (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    MonotoneOn (fun u => ((Q a b)^[n] u)^p) U := by
  intro u hu v hv huv
  apply pow_le_pow_left₀ ((qU ha hb).iterate n hu).1
  induction n with
  | zero => exact huv
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact qm ha hb ((qU ha hb).iterate n hu) ((qU ha hb).iterate n hv) ih

private def left (f : ℝ → ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, f ((i : ℝ)/N))/N

private lemma rectangles {f : ℝ → ℝ} (hc : Continuous f) (hm : MonotoneOn f U)
    (hf : MapsTo f U U) {N : ℕ} (hN : 0 < N) :
    0 ≤ left f N ∧ left f N ≤ (∫ x in (0:ℝ)..1, f x) ∧
      (∫ x in (0:ℝ)..1, f x) ≤ left f N + 1/N ∧ (∫ x in (0:ℝ)..1, f x) ≤ 1 := by
  let t (i : ℕ) := (i : ℝ)/N
  have hn : (0:ℝ) < N := by positivity
  have h₀ : t 0 = 0 := by simp [t]
  have h₁ : t N = 1 := div_self hn.ne'
  have hmon : Monotone t :=
    fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hn.le
  have ht (i : ℕ) (hi : i ≤ N) : t i ∈ U :=
    ⟨h₀ ▸ hmon (Nat.zero_le i),h₁ ▸ hmon hi⟩
  have he : (∫ x in (0:ℝ)..1, f x) =
      ∑ i ∈ Finset.range N, ∫ x in t i..t (i+1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _),
      h₀,h₁]
  have hcell (i : ℕ) (hi : i ∈ Finset.range N) :
      f (t i)/N ≤ (∫ x in t i..t (i+1), f x) ∧
      (∫ x in t i..t (i+1), f x) ≤ f (t (i+1))/N := by
    have h := Finset.mem_range.mp hi
    have hl := ht i h.le
    have hr := ht (i+1) h
    have hsub (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1))) : x ∈ U :=
      ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩
    have hs (c : ℝ) : (∫ _ in t i..t (i+1), c) = c/N := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold t
      push_cast
      ring
    rw [← hs,← hs (f (t (i+1)))]
    exact ⟨intervalIntegral.integral_mono_on (hmon (Nat.le_succ i))
        intervalIntegrable_const (hc.intervalIntegrable _ _)
        (fun x hx => hm hl (hsub x hx) hx.1),
      intervalIntegral.integral_mono_on (hmon (Nat.le_succ i))
        (hc.intervalIntegrable _ _) intervalIntegrable_const
        (fun x hx => hm (hsub x hx) hr hx.2)⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi =>
    (hf (ht i (Finset.mem_range.mp hi).le)).1) hn.le,?_,?_,?_⟩
  · rw [he,left,Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hcell i hi).1
  · rw [he]
    refine (Finset.sum_le_sum fun i hi => (hcell i hi).2).trans ?_
    rw [← Finset.sum_div,left,← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    apply sub_le_iff_le_add'.mp
    rw [← Finset.sum_sub_distrib]
    change ∑ i ∈ Finset.range N, (f (t (i+1)) - f (t i)) ≤ 1
    rw [Finset.sum_range_sub (fun i => f (t i))]
    exact (sub_le_self _ (hf (ht 0 (Nat.zero_le _))).1).trans (hf (ht N le_rfl)).2
  · calc
      _ ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable _ _) intervalIntegrable_const (fun _ hx => (hf hx).2)
      _ = 1 := by simp

private lemma split (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N*2), f i =
      ∑ j ∈ Finset.range N, (f (j*2) + f (j*2+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ _ (_+1),Finset.sum_range_succ,ih,
      Finset.sum_range_succ,add_assoc]

private lemma refine_left {f : ℝ → ℝ} (hm : MonotoneOn f U)
    {N : ℕ} (hN : 0 < N) : left f N ≤ left f (N*2) := by
  have hn : (0:ℝ) < N := by positivity
  rw [left,left,split]
  push_cast
  rw [le_div_iff₀ (by positivity),← mul_assoc,div_mul_cancel₀ _ hn.ne',Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
  have he : (i:ℝ)*2 / ((N:ℝ)*2) = i/N := by field_simp
  have hu : (i:ℝ)/N ∈ U := ⟨by positivity,(div_le_one hn).mpr (by linarith)⟩
  have hv : ((i:ℝ)*2+1) / ((N:ℝ)*2) ∈ U :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hle : (i:ℝ)/N ≤ ((i:ℝ)*2+1) / ((N:ℝ)*2) := by
    rw [← he]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [he,mul_two]
  exact add_le_add le_rfl (hm hu hv hle)

private lemma series {f : ℝ → ℝ} (hc : Continuous f) (hm : MonotoneOn f U)
    (hf : MapsTo f U U) (h₀ : f 0 = 0) :
    (∀ m : ℕ, 0 ≤ left f (2^(m+1)) - left f (2^m)) ∧
      HasSum (fun m : ℕ => left f (2^(m+1)) - left f (2^m)) (∫ x in (0:ℝ)..1, f x) := by
  have hp (m : ℕ) : 0 ≤ left f (2^(m+1)) - left f (2^m) := by
    rw [pow_succ]
    exact sub_nonneg.mpr (refine_left hm (by positivity))
  refine ⟨hp,(hasSum_iff_tendsto_nat_of_nonneg hp _).mpr ?_⟩
  have hzero : left f (2^0) = 0 := by simp [left,h₀]
  simp_rw [Finset.sum_range_sub (fun m => left f (2^m)),hzero,sub_zero]
  have ht : Tendsto (fun m : ℕ => (∫ x in (0:ℝ)..1, f x) - 1 / (↑(2^m:ℕ):ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
    simpa [div_pow] using (tendsto_const_nhds (x := ∫ x in (0:ℝ)..1, f x)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))
  exact ht.squeeze tendsto_const_nhds
    (fun m => sub_le_iff_le_add.mpr (rectangles hc hm hf (by positivity : 0 < 2^m)).2.2.1)
    (fun m => (rectangles hc hm hf (by positivity : 0 < 2^m)).2.1)

private lemma Vbound {x y u v e : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) (hx' : x ≤ u + e)
    (hx₁ : x ≤ 1) (hy : v ≤ y) (hy' : y ≤ v + e) :
    |(y - x^2) - (v - u^2)| ≤ 2 * e := by
  have he : 0 ≤ e := by linarith
  have hs : x^2 - u^2 ≤ 2 * e := by
    rw [sq_sub_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2-(x+u) by linarith)]
  exact abs_le.mpr ⟨by linarith,by nlinarith [pow_le_pow_left₀ hu hx 2]⟩

private lemma stats (ha : 0 < a) (hb : 0 < b) (n : ℕ) : Stats a b n := by
  refine ⟨prob ha hb n,fun _ hx => cdf ha hb n hx,as_moment ha hb n,?_,?_⟩
  · intro p hp
    exact series (((qc ha hb).iterate n).pow p) (test_mono ha hb n p) (testU ha hb n p)
      (by change ((Q a b)^[n] 0)^p = 0; rw [q_zero ha,zero_pow hp.ne'])
  intro N hN
  have h (p : ℕ) :
      0 ≤ grid a b n p N ∧ grid a b n p N ≤ moment a b n p ∧
      moment a b n p ≤ grid a b n p N + 1/N ∧ moment a b n p ≤ 1 :=
    rectangles (((qc ha hb).iterate n).pow p) (test_mono ha hb n p) (testU ha hb n p) hN
  refine ⟨fun p => ⟨(h p).2.1,(h p).2.2.1⟩,?_⟩
  simpa only [V,mul_one_div] using Vbound (h 1).1 (h 1).2.1 (h 1).2.2.1 (h 1).2.2.2
    (h 2).2.1 (h 2).2.2.1

private lemma decreasing (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : 1 ≤ b)
    (p : ℕ) : Antitone (fun n => moment a b n p) := by
  refine antitone_nat_of_succ_le (fun n => intervalIntegral.integral_mono_on zero_le_one
    (((qc ha hb).iterate (n+1)).pow p |>.intervalIntegrable _ _)
    (((qc ha hb).iterate n).pow p |>.intervalIntegrable _ _) ?_)
  intro u hu
  have hx := (qU ha hb).iterate n hu
  have hx' := reflU (powU (reflU hx) (inv_nonneg.mpr hb.le))
  apply pow_le_pow_left₀ ((qU ha hb).iterate (n+1) hu).1
  rw [Function.iterate_succ_apply']
  exact (Real.rpow_le_self_of_le_one hx'.1 hx'.2 ((one_le_inv₀ ha).mpr ha')).trans
    (by linarith [Real.self_le_rpow_of_le_one (reflU hx).1 (reflU hx).2 ((inv_le_one₀ hb).mpr hb')])

private lemma increasing (ha : 0 < a) (hb : 0 < b) (ha' : 1 ≤ a) (hb' : b ≤ 1)
    (p : ℕ) : Monotone (fun n => moment a b n p) := by
  refine monotone_nat_of_le_succ (fun n => intervalIntegral.integral_mono_on zero_le_one
    (((qc ha hb).iterate n).pow p |>.intervalIntegrable _ _)
    (((qc ha hb).iterate (n+1)).pow p |>.intervalIntegrable _ _) ?_)
  intro u hu
  have hx := (qU ha hb).iterate n hu
  have hx' := reflU (powU (reflU hx) (inv_nonneg.mpr hb.le))
  apply pow_le_pow_left₀ hx.1
  rw [Function.iterate_succ_apply']
  exact le_trans
    (by linarith [Real.rpow_le_self_of_le_one (reflU hx).1 (reflU hx).2 ((one_le_inv₀ hb).mpr hb')])
    (Real.self_le_rpow_of_le_one hx'.1 hx'.2 ((inv_le_one₀ ha).mpr ha'))

private lemma q_power {u : ℝ} (hu : 0 ≤ u) (a : ℝ) (n : ℕ) :
    (Q a 1)^[n] u = u^((a^n)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [Q,inv_one,Real.rpow_one,sub_sub_cancel,← Real.rpow_mul hu,pow_succ,
      mul_inv_rev,mul_comm]

private lemma exact_power (ha : 0 < a) (n p : ℕ) :
    moment a 1 n p = a^n / (a^n + p) := by
  have h : 0 ≤ (a^n)⁻¹ * (p:ℝ) := by positivity
  have hp : 0 < (a^n)⁻¹ * (p:ℝ) + 1 := by positivity
  calc
    _ = ∫ u in (0:ℝ)..1, u^((a^n)⁻¹ * (p:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      dsimp only
      rw [q_power hu.1,Real.rpow_mul_natCast hu.1]
    _ = _ := by
      rw [integral_rpow (Or.inl (by linarith)),Real.one_rpow,Real.zero_rpow hp.ne',sub_zero]
      field_simp
      ring

private def v (t : ℝ) := t / ((1+t)^2 * (2+t))

private lemma v_eq (ha : 0 < a) (n : ℕ) : V a 1 n = v (a^n) := by
  rw [V,exact_power ha,exact_power ha,v]
  push_cast
  field_simp
  ring

private lemma v_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    v x ≤ v y ↔ 0 ≤ (y-x)*(2-x*y*(4+x+y)) := by
  rw [v,v,div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

private lemma v_step (ha : 0 < a) (n : ℕ) :
    V a 1 n ≤ V a 1 (n+1) ↔
      0 ≤ (a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1))) := by
  rw [v_eq ha,v_eq ha,v_order (by positivity) (by positivity),
    show a^(n+1) - a^n = a^n*(a-1) by ring,mul_assoc]
  exact mul_nonneg_iff_of_pos_left (by positivity)

private lemma q_cont (ha : 0 < a) (hb : 0 < b) (n : ℕ) (u : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => (Q z.1 z.2)^[n] u) (a,b) := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply',Q]
    exact (continuousAt_const.sub ((continuousAt_const.sub ih).rpow
      (continuousAt_snd.inv₀ hb.ne') (Or.inr (inv_pos.mpr hb)))).rpow
      (continuousAt_fst.inv₀ ha.ne') (Or.inr (inv_pos.mpr ha))

private lemma m_cont (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    ContinuousAt (fun z : ℝ × ℝ => moment z.1 z.2 n p) (a,b) := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), 0 < z.1 ∧ 0 < z.2 :=
    ((continuousAt_fst (p := (a,b))).eventually (lt_mem_nhds ha)).and
      ((continuousAt_snd (p := (a,b))).eventually (lt_mem_nhds hb))
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun z : ℝ × ℝ => fun u => ((Q z.1 z.2)^[n] u)^p) (bound := fun _ => 1)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [h] with z hz
    exact (((qc hz.1 hz.2).iterate n).pow p).aestronglyMeasurable
  · filter_upwards [h] with z hz
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hU := testU hz.1 hz.2 n p (show u ∈ U from ⟨hu.1.le,hu.2⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg hU.1]
    exact hU.2
  · exact ae_of_all _ fun u _ => (q_cont ha hb n u).pow p

private lemma V_cont (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ContinuousAt (fun z : ℝ × ℝ => V z.1 z.2 n) (a,b) :=
  (m_cont ha hb n 2).sub ((m_cont ha hb n 1).pow 2)

private lemma peak : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
    V z.1 z.2 1 < V z.1 z.2 2 ∧ V z.1 z.2 3 < V z.1 z.2 2 := by
  have h := V_cont (show (0:ℝ) < 4/5 by norm_num) zero_lt_one
  have hl : V (4/5) 1 1 < V (4/5) 1 2 := by
    norm_num [v_eq (show (0:ℝ) < 4/5 by norm_num),v]
  have hr : V (4/5) 1 3 < V (4/5) 1 2 := by
    norm_num [v_eq (show (0:ℝ) < 4/5 by norm_num),v]
  exact ((h 1).tendsto.eventually_lt (h 2).tendsto hl).and
    ((h 3).tendsto.eventually_lt (h 2).tendsto hr)

end
end ShapeIteration

open ShapeIteration

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  exact ⟨fun _ _ ha hb => ⟨stats ha hb,decreasing ha hb,increasing ha hb⟩,
    fun _ ha n => ⟨exact_power ha n,v_eq ha n,v_step ha n⟩,peak⟩

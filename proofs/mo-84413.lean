import OMAStatements.S_mo_84413

open Complex Set Filter Topology
open OMA.S_mo_84413

noncomputable section
namespace StripTraces

variable {r : ℕ → ℝ} {G : ℂ → SeqSpace} {M A θ : ℝ} {x : SeqSpace}

lemma open_inside : IsOpen interiorStrip := isOpen_Ioo.preimage continuous_re

lemma closed_strip : IsClosed strip := isClosed_Icc.preimage continuous_re

lemma in_strip : interiorStrip ⊆ strip := preimage_mono Ioo_subset_Icc_self

lemma theta_in (hθ : θ ∈ Ioo (0:ℝ) 1) : (θ:ℂ) ∈ interiorStrip := hθ

lemma re_slide (z : ℂ) (h : ℝ) : (slide z h).re = z.re := by simp [slide, mul_re]

lemma slide_mem {z : ℂ} (hz : z ∈ strip) (h : ℝ) : slide z h ∈ strip := by
  change (slide z h).re ∈ Icc (0:ℝ) 1
  rwa [re_slide]

lemma slide_in {z : ℂ} (hz : z ∈ interiorStrip) (h : ℝ) : slide z h ∈ interiorStrip := by
  change (slide z h).re ∈ Ioo (0:ℝ) 1
  rwa [re_slide]

lemma boundary_mem {z : ℂ} (hz : edge z) : z ∈ strip := by
  change z.re ∈ Icc (0:ℝ) 1
  rcases hz with h | h <;> norm_num [h]

lemma slide_dist (z : ℂ) (h : ℝ) : dist (slide z h) z = |h| := by
  simp [slide, dist_eq_norm]

lemma slide_norm (z : ℂ) (h : ℝ) : ‖slide z h‖ ≤ ‖z‖ + |h| := by
  apply (norm_add_le ..).trans
  simp

lemma slide_cont (h : ℝ) : Continuous fun z => slide z h := by unfold slide; fun_prop

lemma slide_diff (h : ℝ) : Differentiable ℂ fun z => slide z h := by unfold slide; fun_prop

lemma delta_regular (hg : Regular G) (h : ℝ) : Regular (delta G h) where
  cont := (hg.cont.comp (slide_cont h).continuousOn (fun _ hz => slide_mem hz h)).sub hg.cont
  diff := (hg.diff.comp (slide_diff h).differentiableOn (fun _ hz => slide_in hz h)).sub hg.diff
  growth := by
    obtain ⟨C, hC, hb⟩ := hg.growth
    refine ⟨C * (2 + |h|), by positivity, fun z hz => ?_⟩
    apply (norm_sub_le ..).trans
    apply (add_le_add (hb _ (slide_mem hz h)) (hb _ hz)).trans
    nlinarith [mul_le_mul_of_nonneg_left (slide_norm z h) hC,
      mul_nonneg (mul_nonneg hC (norm_nonneg z)) (abs_nonneg h)]

def ev (n : ℕ) : SeqSpace →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ n

def twist (r : ℕ → ℝ) (F : ℂ → SeqSpace) (n : ℕ) (z : ℂ) : ℂ :=
  exp ((r n : ℂ) * z) * F z n

lemma twist_norm (r : ℕ → ℝ) (F : ℂ → SeqSpace) (n : ℕ) (z : ℂ) :
    ‖twist r F n z‖ = wt r z n * ‖F z n‖ := by
  simp [twist, norm_exp, mul_re, wt]

lemma twist_diff (hg : DifferentiableOn ℂ G interiorStrip) (r : ℕ → ℝ) (n : ℕ) :
    DifferentiableOn ℂ (twist r G n) interiorStrip := by
  have he : Differentiable ℂ (fun z => exp ((r n : ℂ) * z)) := by fun_prop
  exact he.differentiableOn.mul ((ev n).differentiable.comp_differentiableOn hg)

lemma twist_cont (hg : Regular G) (r : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (twist r G n) strip := by
  have he : Continuous (fun z => exp ((r n : ℂ) * z)) := by fun_prop
  exact he.continuousOn.mul ((ev n).continuous.comp_continuousOn hg.cont)

lemma wt_pos (r : ℕ → ℝ) (z : ℂ) (n : ℕ) : 0 < wt r z n := Real.exp_pos _

lemma wt_ge_one (hr : ∀ n, 1 ≤ r n) {z : ℂ} (hz : z ∈ strip) (n : ℕ) : 1 ≤ wt r z n :=
  Real.one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans (hr n)) hz.1)

lemma wt_slide (r : ℕ → ℝ) (z : ℂ) (h : ℝ) (n : ℕ) : wt r (slide z h) n = wt r z n := by
  rw [wt, re_slide, wt]

def InsideBound (r : ℕ → ℝ) (F : ℂ → SeqSpace) (M : ℝ) : Prop :=
  ∀ z ∈ interiorStrip, ∀ n, wt r z n * ‖F z n‖ ≤ M


/- Apply the strip maximum principle to one coordinate at a time.
   The exponential weight is bounded along the whole strip for fixed n. -/

lemma inside_of_boundary (hr : ∀ n, 1 ≤ r n) (hg : Regular G) (hb : ValueBound r G M) :
    InsideBound r G M := by
  intro z hz n
  have hd : DiffContOnCl ℂ (twist r G n) interiorStrip :=
    ⟨twist_diff hg.diff r n, (twist_cont hg r n).mono (closure_minimal in_strip closed_strip)⟩
  rw [← twist_norm]
  apply PhragmenLindelof.vertical_strip hd _ _ _ (in_strip hz).1 (in_strip hz).2
  · obtain ⟨C, hC, hc⟩ := hg.growth
    refine ⟨1, by norm_num; linarith [Real.pi_gt_three], 1,
      Asymptotics.IsBigO.of_bound (Real.exp (r n) * C) ?_⟩
    apply eventually_inf_principal.mpr
    refine Eventually.of_forall fun w hw => ?_
    have hs := in_strip hw
    have he : 1 + ‖w‖ ≤ Real.exp (Real.exp |w.im|) := by
      have hn := norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg hs.1] at hn
      linarith [hs.2, Real.add_one_le_exp |w.im|, Real.add_one_le_exp (Real.exp |w.im|)]
    have hwt : wt r w n ≤ Real.exp (r n) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (zero_le_one.trans (hr n)) hs.2)
    simp only [twist_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, mul_assoc]
    exact mul_le_mul hwt (((G w).norm_coe_le_norm _).trans
      ((hc w hs).trans (mul_le_mul_of_nonneg_left he hC))) (norm_nonneg _) (Real.exp_pos _).le
  · intro w hw
    rw [twist_norm]
    exact hb w (Or.inl hw) n
  · intro w hw
    rw [twist_norm]
    exact hb w (Or.inr hw) n


lemma step_tendsto :
    Tendsto (fun h : ℝ => I * (h:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ => I * (h:ℂ)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hh)

lemma deriv_inside (hr : ∀ n, 1 ≤ r n) (hg : Regular G) (hb : LipBound r G M) :
    InsideBound r (deriv G) M := by
  intro z hz n
  have hd := (hg.diff.differentiableAt (open_inside.mem_nhds hz)).hasDerivAt
  have ht := (ev n).continuous.continuousAt.tendsto.comp
    (hd.tendsto_slope_zero.comp step_tendsto)
  apply le_of_tendsto (ht.norm.const_mul (wt r z n))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have he := inside_of_boundary hr (delta_regular hg h) (hb h) z hz n
  change wt r z n * ‖ev n ((I * (h:ℂ))⁻¹ • (delta G h z))‖ ≤ M
  rw [map_smul, norm_smul, norm_inv, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    mul_left_comm, inv_mul_le_iff₀ (abs_pos.mpr (show h ≠ 0 from hh)), mul_comm |h|]
  exact he

lemma deriv_delta (hg : Regular G) (h : ℝ) {z : ℂ} (hz : z ∈ interiorStrip) :
    deriv (delta G h) z = delta (deriv G) h z := by
  have ha := (hg.diff.differentiableAt (open_inside.mem_nhds (slide_in hz h))).hasDerivAt
  have hb := (hg.diff.differentiableAt (open_inside.mem_nhds hz)).hasDerivAt
  have ht : HasDerivAt (fun w => slide w h) 1 z := (hasDerivAt_id' z).add_const _
  have hc : HasDerivAt (fun w => G (slide w h)) (deriv G (slide z h)) z := by
    simpa only [one_smul, Function.comp_def] using! ha.scomp z ht
  exact (hc.sub hb).deriv

lemma shift_inside (hr : ∀ n, 1 ≤ r n) (hg : Regular G) (hb : ShiftBound r G A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, InsideBound r (delta (deriv G) h) (A + ε) := by
  filter_upwards [hb _ hε] with h hh
  intro z hz n
  rw [← deriv_delta hg h hz]
  exact deriv_inside hr (delta_regular hg h) hh z hz n


/- A shift by half a period reverses the sign of the exponential.
   The bounded holomorphic product itself moves by only O(1/r n). -/

def halfTurn (r : ℕ → ℝ) (n : ℕ) : ℝ := Real.pi / r n

lemma turn_zero (hr : Tendsto r atTop atTop) : Tendsto (halfTurn r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hr

lemma reverse (hr : ∀ n, 1 ≤ r n) (n : ℕ) (z : ℂ) :
    exp ((r n : ℂ) * slide z (halfTurn r n)) = -exp ((r n : ℂ) * z) := by
  have hn : (r n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le (hr n)).ne'
  rw [slide, halfTurn, ofReal_div, mul_add, Complex.exp_add,
    show (r n : ℂ) * (I * ((Real.pi : ℂ) / r n)) = (Real.pi : ℂ) * I by field_simp,
    Complex.exp_pi_mul_I, mul_neg_one]

lemma turn_ineq (hr : ∀ n, 1 ≤ r n) (n : ℕ) (z : ℂ) (F : ℂ → SeqSpace) :
    2 * (wt r z n * ‖F z n‖) ≤
      dist (twist r F n (slide z (halfTurn r n))) (twist r F n z) +
      wt r z n * ‖delta F (halfTurn r n) z n‖ := by
  let h := halfTurn r n
  let c := exp ((r n : ℂ) * z)
  have he : (2:ℂ) * twist r F n z =
      (twist r F n z - twist r F n (slide z h)) - c * delta F h z n := by
    change (2:ℂ) * (c * F z n) =
      (c * F z n - exp ((r n : ℂ) * slide z (halfTurn r n)) * F (slide z h) n) -
        c * (F (slide z h) n - F z n)
    rw [reverse hr]
    unfold c
    ring
  calc
    _ = ‖(2:ℂ) * twist r F n z‖ := by rw [norm_mul, twist_norm]; norm_num
    _ ≤ _ := by
      rw [he, dist_comm, dist_eq_norm]
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      have hc : ‖c‖ = wt r z n := by simp [c, wt, norm_exp, mul_re]
      rw [hc]

lemma small_twist (hθ : θ ∈ Ioo (0:ℝ) 1) (hr : Tendsto r atTop atTop)
    (hd : DifferentiableOn ℂ G interiorStrip) (hb : InsideBound r G M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      dist (twist r G n (slide θ (halfTurn r n))) (twist r G n θ) < ε := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (open_inside.mem_nhds (theta_in hθ))
  have hs : Tendsto (fun n => |halfTurn r n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (turn_zero hr).abs
  have ht : Tendsto (fun n => (2*M/ρ) * |halfTurn r n|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.const_mul (2*M/ρ)
  filter_upwards [hs.eventually (gt_mem_nhds hρ), ht.eventually (gt_mem_nhds hε)] with n h₁ h₂
  have hm : MapsTo (twist r G n) (Metric.ball (θ:ℂ) ρ)
      (Metric.closedBall (twist r G n θ) (2*M)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, two_mul]
    apply (norm_sub_le ..).trans
    rw [twist_norm, twist_norm]
    exact add_le_add (hb _ (hball hw) n) (hb _ (theta_in hθ) n)
  have hx : slide θ (halfTurn r n) ∈ Metric.ball (θ:ℂ) ρ := by
    rwa [Metric.mem_ball, slide_dist]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((twist_diff hd r n).mono hball) hm hx
  rw [slide_dist] at h
  exact h.trans_lt h₂


def Tail (r : ℕ → ℝ) (θ : ℝ) (x : SeqSpace) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 * (wt r θ n * ‖x n‖) ≤ A + ε

lemma tail_of_shifts (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : DifferentiableOn ℂ G interiorStrip)
    (hb : InsideBound r G M)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝 0, InsideBound r (delta G h) (A+ε)) :
    Tail r θ (G θ) A := by
  intro ε hε
  filter_upwards [small_twist hθ ht hd hb (half_pos hε),
    (turn_zero ht).eventually (hs _ (half_pos hε))] with n hn hn'
  exact (turn_ineq hr n θ G).trans ((add_le_add hn.le (hn' _ (theta_in hθ) n)).trans
    (by linarith))

lemma necessary (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hg : Regular G) (hb : LipBound r G M)
    (hs : ShiftBound r G A) (hd : HasDerivAt G x (θ:ℂ)) :
    (∀ n : ℕ, wt r θ n * ‖x n‖ ≤ M) ∧ Tail r θ x A := by
  have hi := deriv_inside hr hg hb
  rw [← hd.deriv]
  exact ⟨hi _ (theta_in hθ), tail_of_shifts hr ht hθ (hg.diff.deriv open_inside) hi
    (fun _ hε => shift_inside hr hg hs hε)⟩

lemma value_tail (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hf : ValueClass r G) : Tail r θ (G θ) 0 := by
  obtain ⟨hg, ⟨B, _, hb⟩, hs⟩ := hf
  apply tail_of_shifts hr ht hθ hg.diff (inside_of_boundary hr hg hb)
  intro ε hε
  rw [zero_add]
  filter_upwards [hs ε hε] with h hh
  exact inside_of_boundary hr (delta_regular hg h) hh


/- Dividing each diagonal exponential by its frequency gives a uniformly
   convergent primitive even when the weighted sequence has no decay. -/

def term (r : ℕ → ℝ) (θ : ℝ) (x : SeqSpace) (n : ℕ) (z : ℂ) :=
  exp ((r n : ℂ) * ((θ:ℂ) - z)) * x n / (-(r n : ℂ))

lemma term_norm (hr : ∀ n, 1 ≤ r n) (θ : ℝ) (x : SeqSpace) (n : ℕ) (z : ℂ) :
    wt r z n * ‖term r θ x n z‖ = wt r θ n * ‖x n‖ / r n := by
  rw [term, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le (hr n)), norm_mul, norm_exp, ← mul_div_assoc, ← mul_assoc]
  unfold wt
  rw [← Real.exp_add]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
  ring_nf

lemma term_bound (hr : ∀ n, 1 ≤ r n) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M) (n : ℕ)
    {z : ℂ} (hz : z ∈ strip) : ‖term r θ x n z‖ ≤ M / r n := by
  apply (le_mul_of_one_le_left (norm_nonneg _) (wt_ge_one hr hz n)).trans
  rw [term_norm hr]
  exact div_le_div_of_nonneg_right (hb n) (zero_le_one.trans (hr n))

def unitSeq (n : ℕ) : SeqSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k => if k = n then (1:ℂ) else 0) 1 (by intro k; split <;> simp)

def partialPrim (r : ℕ → ℝ) (θ : ℝ) (x : SeqSpace) (N : ℕ) (z : ℂ) : SeqSpace :=
  ∑ n ∈ Finset.range N, term r θ x n z • unitSeq n

lemma pp_diff (r : ℕ → ℝ) (θ : ℝ) (x : SeqSpace) (N : ℕ) :
    Differentiable ℂ (partialPrim r θ x N) := by
  unfold partialPrim term
  fun_prop

lemma pp_apply (r : ℕ → ℝ) (θ : ℝ) (x : SeqSpace) (N n : ℕ) (z : ℂ) :
    partialPrim r θ x N z n = if n < N then term r θ x n z else 0 := by
  change ev n (∑ k ∈ Finset.range N, term r θ x k z • unitSeq k) = _
  rw [map_sum]
  have ha (k : ℕ) : ev n (term r θ x k z • unitSeq k) =
      term r θ x k z * (if n = k then 1 else 0) := rfl
  simp_rw [ha, mul_ite, mul_one, mul_zero]
  simp

open scoped Classical in
def primitive (hr : ∀ n, 1 ≤ r n) (hm : 0 ≤ M) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M)
    (z : ℂ) : SeqSpace :=
  if hz : z ∈ strip then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => term r θ x n z) M
      (fun n => (term_bound hr hb n hz).trans (div_le_self hm (hr n)))
  else 0

lemma prim_apply (hr : ∀ n, 1 ≤ r n) (hm : 0 ≤ M) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M)
    {z : ℂ} (hz : z ∈ strip) (n : ℕ) : primitive hr hm hb z n = term r θ x n z := by
  rw [primitive, dif_pos hz]
  rfl

lemma prim_regular (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hm : 0 ≤ M) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M) : Regular (primitive hr hm hb) := by
  have hu : TendstoUniformlyOn (partialPrim r θ x) (primitive hr hm hb) atTop strip := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hv : Tendsto (fun n => M / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop N] with k hk z hz
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro n
    change ‖primitive hr hm hb z n - partialPrim r θ x k z n‖ ≤ _
    rw [prim_apply hr hm hb hz, pp_apply]
    split
    · rw [sub_self, norm_zero]; exact (half_pos hε).le
    · next hn =>
        rw [sub_zero]
        exact (term_bound hr hb n hz).trans (hN n (hk.trans (le_of_not_gt hn))).le
  refine ⟨hu.continuousOn (Eventually.of_forall fun n =>
    (pp_diff r θ x n).continuous.continuousOn).frequently, ?_, M, hm, ?_⟩
  · exact (hu.mono in_strip).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (pp_diff r θ x n).differentiableOn) open_inside
  intro z hz
  apply le_trans _ (le_mul_of_one_le_right hm (le_add_of_nonneg_right (norm_nonneg z)))
  apply (BoundedContinuousFunction.norm_le hm).mpr
  intro n
  rw [prim_apply hr hm hb hz]
  exact (term_bound hr hb n hz).trans (div_le_self hm (hr n))

lemma prim_deriv (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hm : 0 ≤ M) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M) : HasDerivAt (primitive hr hm hb) x (θ:ℂ) := by
  have hd := ((prim_regular hr ht hm hb).diff.differentiableAt
    (open_inside.mem_nhds (theta_in hθ))).hasDerivAt
  suffices he : deriv (primitive hr hm hb) (θ:ℂ) = x by rwa [he] at hd
  ext n
  have hd' := (ev n).hasFDerivAt.comp_hasDerivAt (θ:ℂ) hd
  have ho : HasDerivAt (term r θ x n) (x n) (θ:ℂ) := by
    have hn : (r n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le (hr n)).ne'
    have hh := ((((hasDerivAt_id' (θ:ℂ)).const_sub (θ:ℂ)).const_mul (r n:ℂ)).cexp.mul_const
      (x n)).div_const (-(r n:ℂ))
    simp only [sub_self, mul_zero, exp_zero, one_mul, mul_neg, mul_one] at hh
    rw [show -(r n:ℂ) * x n / -(r n:ℂ) = x n by field_simp] at hh
    exact hh
  apply hd'.unique
  apply ho.congr_of_eventuallyEq
  filter_upwards [open_inside.mem_nhds (theta_in hθ)] with z hz
  exact prim_apply hr hm hb (in_strip hz) n


def factor (r : ℕ → ℝ) (n : ℕ) (h : ℝ) : ℂ := exp (I * ((-(r n * h) : ℝ) : ℂ)) - 1

lemma factor_small (hr : ∀ n, 1 ≤ r n) (n : ℕ) (h : ℝ) :
    ‖factor r n h‖ ≤ r n * |h| := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (zero_lt_one.trans_le (hr n))]

lemma factor_two (r : ℕ → ℝ) (n : ℕ) (h : ℝ) : ‖factor r n h‖ ≤ 2 := by
  apply (norm_sub_le ..).trans
  rw [norm_exp, norm_one]
  norm_num [mul_re]

lemma factor_cont (r : ℕ → ℝ) (n : ℕ) : Continuous (factor r n) := by
  unfold factor
  fun_prop

section
variable (hr : ∀ n, 1 ≤ r n) (hm : 0 ≤ M) (hb : ∀ n, wt r θ n * ‖x n‖ ≤ M)

lemma delta_coord (n : ℕ) (h : ℝ) {z : ℂ} (hz : z ∈ strip) :
    delta (primitive hr hm hb) h z n = term r θ x n z * factor r n h := by
  change primitive hr hm hb (slide z h) n - primitive hr hm hb z n = _
  rw [prim_apply hr hm hb (slide_mem hz h), prim_apply hr hm hb hz]
  unfold term factor slide
  rw [show (r n : ℂ) * ((θ:ℂ) - (z + I * h)) =
    (r n : ℂ) * ((θ:ℂ) - z) + I * ((-(r n * h) : ℝ) : ℂ) by push_cast; ring, exp_add]
  ring

lemma double_coord (n : ℕ) (h t : ℝ) {z : ℂ} (hz : z ∈ strip) :
    delta (delta (primitive hr hm hb) h) t z n =
      delta (primitive hr hm hb) t z n * factor r n h := by
  change delta (primitive hr hm hb) h (slide z t) n - delta (primitive hr hm hb) h z n = _
  rw [delta_coord hr hm hb _ _ (slide_mem hz t), delta_coord hr hm hb _ _ hz, ← sub_mul]
  change _ = (primitive hr hm hb (slide z t) n - primitive hr hm hb z n) * _
  rw [prim_apply hr hm hb (slide_mem hz t), prim_apply hr hm hb hz]

lemma coord_lip (n : ℕ) (h : ℝ) {z : ℂ} (hz : z ∈ strip) :
    wt r z n * ‖delta (primitive hr hm hb) h z n‖ ≤ (wt r θ n * ‖x n‖) * |h| := by
  rw [delta_coord hr hm hb n h hz, norm_mul, ← mul_assoc, term_norm hr]
  have hn := zero_lt_one.trans_le (hr n)
  have hw := wt_pos r θ n
  exact (mul_le_mul_of_nonneg_left (factor_small hr n h) (by positivity :
    0 ≤ wt r θ n * ‖x n‖ / r n)).trans_eq (by field_simp)

lemma prim_lip : LipBound r (primitive hr hm hb) M := by
  intro h z hz n
  exact (coord_lip hr hm hb n h (boundary_mem hz)).trans
    (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg h))

lemma prim_shift (hA : 0 ≤ A) (ha : Tail r θ x A) : ShiftBound r (primitive hr hm hb) A := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha ε hε)
  have hf : ∀ᶠ h : ℝ in 𝓝 0, ∀ n ∈ (Finset.range N : Finset ℕ),
      (wt r θ n * ‖x n‖) * ‖factor r n h‖ ≤ A + ε := by
    apply (eventually_all_finite (Finset.range N).finite_toSet).mpr
    intro n _
    have hc := (continuous_const.mul (factor_cont r n).norm :
      Continuous fun h => (wt r θ n * ‖x n‖) * ‖factor r n h‖)
    refine (hc.tendsto 0).eventually (ge_mem_nhds ?_)
    change wt r θ n * ‖x n‖ * ‖factor r n 0‖ < A + ε
    simp only [factor, mul_zero, neg_zero, ofReal_zero, Complex.exp_zero, sub_self, norm_zero]
    positivity
  filter_upwards [hf] with h hh
  intro t z hz n
  have he : (wt r θ n * ‖x n‖) * ‖factor r n h‖ ≤ A + ε := by
    rcases lt_or_ge n N with hn|hn
    · exact hh n (Finset.mem_range.mpr hn)
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (factor_two r n h)
        (mul_nonneg (wt_pos r θ n).le (norm_nonneg _))).trans (hN n hn)
  rw [double_coord hr hm hb _ _ _ (boundary_mem hz), norm_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (coord_lip hr hm hb n t (boundary_mem hz))
    (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end


lemma exact_bounds (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hm : 0 ≤ M) (hA : 0 ≤ A) :
    (∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G M ∧ ShiftBound r G A ∧
        HasDerivAt G x (θ : ℂ)) ↔
    (∀ n : ℕ, wt r θ n * ‖x n‖ ≤ M) ∧ Tail r θ x A := by
  constructor
  · rintro ⟨G, hg, hb, hs, hd⟩
    exact necessary hr ht hθ hg hb hs hd
  · rintro ⟨hb, hs⟩
    exact ⟨primitive hr hm hb, prim_regular hr ht hm hb, prim_lip hr hm hb,
      prim_shift hr hm hb hA hs, prim_deriv hr ht hθ hm hb⟩

lemma separate (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ∃ x : SeqSpace, (∀ n : ℕ, wt r θ n * ‖x n‖ = 1) ∧
      (∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G 1 ∧ ShiftBound r G 2 ∧
        HasDerivAt G x (θ : ℂ)) ∧
      ¬ ∃ F : ℂ → SeqSpace, ValueClass r F ∧ F (θ : ℂ) = x := by
  let a := fun n => ((wt r θ n : ℂ)⁻¹)
  have hn (n) : ‖a n‖ = (wt r θ n)⁻¹ := by
    unfold a
    rw [norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos (wt_pos r θ n)]
  have hb (n) : ‖a n‖ ≤ 1 := by
    rw [hn]
    exact inv_le_one_of_one_le₀ (wt_ge_one hr (in_strip (theta_in hθ)) n)
  let x := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete a 1 hb
  have hx (n) : wt r θ n * ‖x n‖ = 1 := by
    change wt r θ n * ‖a n‖ = 1
    rw [hn, mul_inv_cancel₀ (wt_pos r θ n).ne']
  refine ⟨x, hx, (exact_bounds hr ht hθ zero_le_one zero_le_two).mpr
    ⟨fun n => (hx n).le, ?_⟩, ?_⟩
  · intro ε hε
    refine Eventually.of_forall fun n => ?_
    rw [hx]
    linarith
  · rintro ⟨F, hf, he⟩
    have hp := value_tail hr ht hθ hf 1 zero_lt_one
    obtain ⟨n, hn⟩ := hp.exists
    rw [he, hx] at hn
    norm_num at hn


end StripTraces
end

open StripTraces

theorem OMA.solution : type_of% @OMA.S_mo_84413.main := by
  intro r hr ht θ hθ
  exact ⟨fun _ _ _ hm ha => exact_bounds hr ht hθ hm ha, separate hr ht hθ⟩

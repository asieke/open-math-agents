import OMAStatements.S_mo_327040

open OMA.S_mo_327040
open MeasureTheory Filter Set
open scoped Topology

/-!
Differentiation can be done on a fixed rectangle locally. Integration by
parts against sin θ gives the radial equation in the first spatial slot,
and against sinh s gives the radial equation in the second slot. At the
center, evenness and the mean of cos² give the Cartesian trace directly.
-/

namespace OMAWave

def jet (g : ℝ → ℝ) (x v w : ℝ) : Prop :=
  HasDerivAt g v x ∧ HasDerivAt (deriv g) w x

noncomputable def edge (z a b : ℝ) : ℝ :=
  1 + (|z| + |a| + 1) / b

noncomputable def quad (B : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..B, ∫ θ in (0 : ℝ)..Real.pi, g s θ

noncomputable def J (f : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (z a b : ℝ) : ℝ :=
  quad (edge z a b) (fun s θ => w s θ * f (z + a * Real.cos θ - b * Real.cosh s))

/-- Initial radial derivative and reduced wave equation at a positive radius
or the regularity and trace identity at the center. -/
def radial (g : ℝ → ℝ) (r q : ℝ) : Prop :=
  ∃ v w : ℝ, jet g r v w ∧
    (0 < r → r * q = r * w + v) ∧
    (r = 0 → v = 0 ∧ q = 2 * w ∧ ∀ a : ℝ, g (-a) = g a)

noncomputable def jtt (f : ℝ → ℝ) (z a b : ℝ) : ℝ :=
  J (deriv (deriv f)) (fun _ _ => 1) z a b

lemma param_interval (B : ℝ) (hB : 0 < B) (g dg : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (hdg : Continuous (Function.uncurry dg))
    (h : ∀ u s : ℝ, HasDerivAt (fun x => g x s) (dg u s) u) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..B, g u s) (∫ s in (0 : ℝ)..B, dg t s) t := by
  -- A single bound on this rectangle works for every parameter near t.
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ Icc 0 B) :=
    (isCompact_closedBall t 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdg.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := dg) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun u => (hg.uncurry_left u).aestronglyMeasurable)
    ((hg.uncurry_left t).intervalIntegrable 0 B)
    (hdg.uncurry_left t).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable 0 B)
    (Eventually.of_forall fun s _ u _ => h u s)).2
  refine Eventually.of_forall fun s hs u hu => ?_
  rw [uIoc_of_le hB.le] at hs
  exact hC (u, s) ⟨hu, Ioc_subset_Icc_self hs⟩

lemma param_inner_continuous (g : ℝ → ℝ → ℝ → ℝ)
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ θ in (0 : ℝ)..Real.pi, g p.1 p.2 θ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => g p.1 p.2)
  exact hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

theorem param_quad (B : ℝ) (hB : 0 < B) (g dg : ℝ → ℝ → ℝ → ℝ)
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hdg : Continuous (fun p : ℝ × ℝ × ℝ => dg p.1 p.2.1 p.2.2))
    (h : ∀ u s θ : ℝ, HasDerivAt (fun x => g x s θ) (dg u s θ) u)
    (t : ℝ) :
    HasDerivAt (fun u => quad B (g u)) (quad B (dg t)) t := by
  refine param_interval B hB
    (fun u s => ∫ θ in (0 : ℝ)..Real.pi, g u s θ)
    (fun u s => ∫ θ in (0 : ℝ)..Real.pi, dg u s θ)
    (param_inner_continuous g hg) (param_inner_continuous dg hdg) ?_ t
  intro u s
  have hs : Continuous (fun p : ℝ × ℝ => (p.1, s, p.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  exact param_interval Real.pi Real.pi_pos (fun x => g x s) (fun x => dg x s)
    (hg.comp hs) (hdg.comp hs) (fun x θ => h x s θ) u

lemma diff_edge_pos (z a : ℝ) {b : ℝ} (hb : 0 < b) : 0 < edge z a b := by
  unfold edge
  positivity

lemma diff_past_edge (z a : ℝ) {b s : ℝ} (hb : 0 < b) (hs : edge z a b ≤ s) (θ : ℝ) :
    z + a * Real.cos θ - b * Real.cosh s < 0 := by
  have hcos : a * Real.cos θ ≤ |a| := by
    calc
      _ ≤ |a * Real.cos θ| := le_abs_self _
      _ = |a| * |Real.cos θ| := abs_mul _ _
      _ ≤ |a| := mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ)
  have hs₀ := (diff_edge_pos z a hb).le.trans hs
  have hsc := (Real.self_le_sinh_iff.mpr hs₀).trans (Real.sinh_lt_cosh s).le
  have hdiv : (|z| + |a| + 1) / b ≤ Real.cosh s :=
    (le_add_of_nonneg_left zero_le_one).trans (hs.trans hsc)
  have hmul := (div_le_iff₀ hb).mp hdiv
  rw [mul_comm] at hmul
  exact sub_neg.mpr ((add_le_add (le_abs_self z) hcos).trans_lt ((lt_add_one _).trans_le hmul))

-- Strict negativity suffices, so the same cutoff works for the derivative of the pulse.
lemma diff_J_fixed {f : ℝ → ℝ} (hc : ∀ x : ℝ, x < 0 → f x = 0)
    (w : ℝ → ℝ → ℝ) (z a : ℝ) {b B : ℝ} (hb : 0 < b) (hB : edge z a b ≤ B) :
    J f w z a b = quad B (fun s θ => w s θ * f (z + a * Real.cos θ - b * Real.cosh s)) := by
  have h₀ := (diff_edge_pos z a hb).le
  unfold J quad
  rw [intervalIntegral.integral_of_le h₀, intervalIntegral.integral_of_le (h₀.trans hB)]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl hB) ?_
  intro s hs
  have hse : edge z a b < s := lt_of_not_ge fun h => hs.2 ⟨hs.1.1, h⟩
  have hz (θ : ℝ) := hc _ (diff_past_edge z a hb hse.le θ)
  simp only [hz, mul_zero, intervalIntegral.integral_zero]

theorem diff_J (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : ∀ u : ℝ, u ≤ 0 → f u = 0)
    (w : ℝ → ℝ → ℝ) (hw : Continuous (Function.uncurry w))
    (z a b v l m t : ℝ) (hb : 0 < b + m * t) :
    HasDerivAt (fun u => J f w (z + v * u) (a + l * u) (b + m * u))
      (J (deriv f) (fun s θ => w s θ * (v + l * Real.cos θ - m * Real.cosh s))
        (z + v * t) (a + l * t) (b + m * t)) t := by
  have hdc : ∀ x : ℝ, x < 0 → deriv f x = 0 := by
    intro x hx
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy using hc y (le_of_lt hy)
  let B := edge (z + v * t) (a + l * t) (b + m * t) + 1
  have hB : edge (z + v * t) (a + l * t) (b + m * t) < B := lt_add_one _
  have hB₀ := (diff_edge_pos _ _ hb).trans hB
  let arg := fun u s θ : ℝ =>
    z + v * u + (a + l * u) * Real.cos θ - (b + m * u) * Real.cosh s
  let speed := fun s θ : ℝ => v + l * Real.cos θ - m * Real.cosh s
  have ha : Continuous (fun p : ℝ × ℝ × ℝ => arg p.1 p.2.1 p.2.2) := by
    unfold arg
    fun_prop
  have hv : Continuous (fun p : ℝ × ℝ × ℝ => speed p.2.1 p.2.2) := by
    unfold speed
    fun_prop
  have hw' : Continuous (fun p : ℝ × ℝ × ℝ => w p.2.1 p.2.2) := hw.comp continuous_snd
  rw [diff_J_fixed hdc _ _ _ hb hB.le]
  refine (param_quad B hB₀ (fun u s θ => w s θ * f (arg u s θ))
    (fun u s θ => w s θ * speed s θ * deriv f (arg u s θ))
    (hw'.mul (hf.continuous.comp ha)) ((hw'.mul hv).mul (hf.continuous_deriv_one.comp ha))
    ?_ t).congr_of_eventuallyEq ?_
  · intro u s θ
    have hd : HasDerivAt (fun x => arg x s θ) (speed s θ) u :=
      (((hasDerivAt_const_mul v).const_add z).add
        (((hasDerivAt_const_mul l).const_add a).mul_const (Real.cos θ))).sub
          (((hasDerivAt_const_mul m).const_add b).mul_const (Real.cosh s))
    rw [mul_assoc, mul_comm (speed s θ)]
    exact ((hf.differentiable one_ne_zero _).hasDerivAt.comp u hd).const_mul (w s θ)
  · have hden : ContinuousAt (fun u => b + m * u) t := by fun_prop
    have he : ContinuousAt (fun u => edge (z + v * u) (a + l * u) (b + m * u)) t := by
      unfold edge
      apply ContinuousAt.add continuousAt_const
      exact ContinuousAt.div (by fun_prop) hden hb.ne'
    filter_upwards [hden.eventually (lt_mem_nhds hb), he.eventually (gt_mem_nhds hB)]
      with u hu hlt
    exact diff_J_fixed (fun x hx => hc x hx.le) w _ _ hu (le_of_lt hlt)

lemma circular_angle (g p : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (a : ℝ)
    (hp : ∀ θ, HasDerivAt p (a * -Real.sin θ) θ) :
    a * (∫ θ in (0 : ℝ)..Real.pi, deriv g (p θ)) =
      a * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * deriv g (p θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * g (p θ) := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun θ => (hp θ).continuousAt
  have hv : Continuous (fun θ => g (p θ)) := hg.continuous.comp hc
  have hd : Continuous (fun θ => deriv g (p θ)) := hg.continuous_deriv_one.comp hc
  have h₁ := (hd.intervalIntegrable (μ := volume) 0 Real.pi).const_mul a
  have h₂ := (((Real.continuous_cos.fun_pow 2).fun_mul hd).intervalIntegrable
    (μ := volume) 0 Real.pi).const_mul a
  have h₃ := (Real.continuous_cos.fun_mul hv).intervalIntegrable
    (μ := volume) 0 Real.pi
  -- The difference is the integral of the derivative of sin θ * g (p θ).
  symm
  rw [← sub_eq_zero, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₂ h₃,
    ← intervalIntegral.integral_sub (h₂.add h₃) h₁]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => Real.sin θ * g (p θ)) ?_ ((h₂.add h₃).sub h₁)).trans ?_
  · intro θ _
    have h := (hg.differentiable_one (p θ)).hasDerivAt.comp θ (hp θ)
    refine ((Real.hasDerivAt_sin θ).mul h).congr_deriv ?_
    simp only [Function.comp_apply, Real.cos_sq']
    ring
  · simp

lemma circular_integrable (g w : ℝ → ℝ) (hg : Continuous g) (hw : Continuous w)
    (z a b B : ℝ) :
    IntervalIntegrable (fun s => ∫ θ in (0 : ℝ)..Real.pi,
      w θ * g (z + a * Real.cos θ - b * Real.cosh s)) volume 0 B := by
  apply Continuous.intervalIntegrable
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem circular_identity (f : ℝ → ℝ) (hf : Causal f) (z a b : ℝ) (_hb : 0 < b) :
    a * jtt f z a b =
      a * J (deriv (deriv f)) (fun _ θ => Real.cos θ ^ 2) z a b +
      J (deriv f) (fun _ θ => Real.cos θ) z a b := by
  have hg : ContDiff ℝ 1 (deriv f) := hf.1.deriv'
  have h₂ := circular_integrable _ _ hg.continuous_deriv_one (Real.continuous_cos.fun_pow 2)
    z a b (edge z a b)
  have h₃ := circular_integrable _ _ hg.continuous Real.continuous_cos z a b (edge z a b)
  unfold jtt J quad
  simp only [one_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h₂.const_mul a) h₃]
  apply intervalIntegral.integral_congr
  intro s _
  apply circular_angle (deriv f) (fun θ => z + a * Real.cos θ - b * Real.cosh s) hg a
  intro θ
  exact (((Real.hasDerivAt_cos θ).const_mul a).const_add z).sub_const (b * Real.cosh s)

theorem circular_center (f : ℝ → ℝ) (hf : Causal f) (z b : ℝ) (hb : 0 < b) :
    J (deriv f) (fun _ θ => Real.cos θ) z 0 b = 0 ∧
    jtt f z 0 b = 2 * J (deriv (deriv f)) (fun _ θ => Real.cos θ ^ 2) z 0 b ∧
    ∀ a : ℝ, kernel f z (-a) b = kernel f z a b := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_mul, zero_add] using (circular_identity f hf z 0 b hb).symm
  · unfold jtt J quad
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [zero_mul, add_zero, one_mul, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_mul_const, integral_cos_sq,
      Real.sin_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]
    ring
  · intro a
    unfold kernel
    rw [abs_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simpa only [Real.cos_pi_sub, neg_mul, mul_neg, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
        (fun θ => f (z + a * Real.cos θ - b * Real.cosh s)) Real.pi)

lemma hyperbolic_edge_deriv {f : ℝ → ℝ} (hf : Causal f) (z a b θ : ℝ) (hb : 0 < b) :
    deriv f (z + a * Real.cos θ - b * Real.cosh (edge z a b)) = 0 := by
  have ha : a * Real.cos θ ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ)
  have he : 0 ≤ edge z a b := by unfold edge; positivity
  have hc : edge z a b ≤ Real.cosh (edge z a b) :=
    (Real.self_le_sinh_iff.mpr he).trans (Real.sinh_lt_cosh _).le
  have hneg : z + a * Real.cos θ - b * Real.cosh (edge z a b) < 0 := by
    apply sub_neg.mpr
    calc
      _ ≤ |z| + |a| := add_le_add (le_abs_self z) ha
      _ < b * edge z a b := by
        rw [edge, mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
        exact (lt_add_one _).trans (lt_add_of_pos_left _ hb)
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hb.le
  have hzero : f =ᶠ[𝓝 (z + a * Real.cos θ - b * Real.cosh (edge z a b))] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hneg] with x hx
    exact hf.2 x (le_of_lt hx)
  exact hzero.deriv_eq.trans (deriv_const _ _)

lemma hyperbolic_integral_linear (b B : ℝ) {u v w : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    (∫ x in (0 : ℝ)..B, b * u x - (b * v x + w x)) =
      b * (∫ x in (0 : ℝ)..B, u x) -
        (b * (∫ x in (0 : ℝ)..B, v x) + ∫ x in (0 : ℝ)..B, w x) := by
  have iu := (hu.intervalIntegrable (μ := volume) 0 B).const_mul b
  have iv := (hv.intervalIntegrable (μ := volume) 0 B).const_mul b
  have iw := hw.intervalIntegrable (μ := volume) 0 B
  rw [intervalIntegral.integral_sub iu (iv.add iw), intervalIntegral.integral_add iv iw,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

-- Integrate a derivative in s with equal endpoint values, interchanging the two integrals.
lemma hyperbolic_quad_of_deriv (b B : ℝ) {u v w : ℝ → ℝ → ℝ} (G : ℝ → ℝ → ℝ)
    (hu : Continuous u.uncurry) (hv : Continuous v.uncurry) (hw : Continuous w.uncurry)
    (hd : ∀ θ s, HasDerivAt (fun t => G t θ) (b * u s θ - (b * v s θ + w s θ)) s)
    (hG : ∀ θ, G B θ = G 0 θ) :
    b * quad B u = b * quad B v + quad B w := by
  let D (s θ : ℝ) := b * u s θ - (b * v s θ + w s θ)
  have hD : Continuous D.uncurry :=
    (continuous_const.mul hu).sub ((continuous_const.mul hv).add hw)
  have hint {g : ℝ → ℝ → ℝ} (hg : Continuous g.uncurry) :
      Continuous (fun s => ∫ θ in (0 : ℝ)..Real.pi, g s θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  apply sub_eq_zero.mp
  calc
    _ = quad B D := by
      unfold quad
      rw [← hyperbolic_integral_linear b B (hint hu) (hint hv) (hint hw)]
      exact intervalIntegral.integral_congr fun s _ =>
        (hyperbolic_integral_linear b Real.pi (hu.uncurry_left s) (hv.uncurry_left s)
          (hw.uncurry_left s)).symm
    _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..B, D s θ) := by
      apply intervalIntegral_intervalIntegral_swap (F := D)
      exact (hD.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    _ = (∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd θ s)
        ((hD.uncurry_right θ).intervalIntegrable 0 B)).trans (sub_eq_zero.mpr (hG θ))
    _ = 0 := intervalIntegral.integral_zero

theorem hyperbolic_identity (f : ℝ → ℝ) (hf : Causal f) (z a b : ℝ) (hb : 0 < b) :
    b * jtt f z a b =
      b * J (deriv (deriv f)) (fun s _ => Real.cosh s ^ 2) z a b +
      J (deriv f) (fun s _ => -Real.cosh s) z a b := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.1.deriv'
  have hc : Continuous (fun p : ℝ × ℝ => z + a * Real.cos p.2 - b * Real.cosh p.1) := by
    fun_prop
  have hc' := hf'.continuous.comp hc
  have hc'' := hf'.continuous_deriv_one.comp hc
  have hcosh := Real.continuous_cosh.comp (continuous_fst : Continuous (@Prod.fst ℝ ℝ))
  unfold jtt J
  simp only [one_mul]
  refine hyperbolic_quad_of_deriv b (edge z a b)
    (fun s θ => Real.sinh s * deriv f (z + a * Real.cos θ - b * Real.cosh s))
    hc'' ((hcosh.pow 2).mul hc'') (hcosh.neg.mul hc') ?_ ?_
  · intro θ s
    have hx := ((Real.hasDerivAt_cosh s).const_mul b).const_sub (z + a * Real.cos θ)
    have hchain := (hf'.differentiable_one _).hasDerivAt.comp s hx
    refine ((Real.hasDerivAt_sinh s).mul hchain).congr_deriv ?_
    simp only [Function.comp_apply, Real.cosh_sq]
    ring
  · intro θ
    rw [hyperbolic_edge_deriv hf z a b θ hb, mul_zero, Real.sinh_zero, zero_mul]

theorem jets_deriv_zero (f : ℝ → ℝ) (hf : Causal f) (u : ℝ) (hu : u ≤ 0) :
    deriv f u = 0 := by
  have h : HasDerivWithinAt f 0 (Iic 0) u :=
    (hasDerivWithinAt_const u (Iic 0) (0 : ℝ)).congr_of_mem hf.2 hu
  exact h.deriv_eq_zero (uniqueDiffOn_Iic 0 u hu)

theorem jets_affine (f : ℝ → ℝ) (hf : Causal f) (z a b v l m t : ℝ)
    (hb : 0 < b + m * t) :
    jet (fun u => kernel f (z + v * u) (a + l * u) (b + m * u)) t
      (J (deriv f) (fun s θ => v + l * Real.cos θ - m * Real.cosh s)
        (z + v * t) (a + l * t) (b + m * t))
      (J (deriv (deriv f)) (fun s θ => (v + l * Real.cos θ - m * Real.cosh s) ^ 2)
        (z + v * t) (a + l * t) (b + m * t)) := by
  have hf₁ : ContDiff ℝ 1 f := hf.1.of_le (by norm_num)
  have hf₂ : ContDiff ℝ 1 (deriv f) := hf.1.deriv'
  have first (u : ℝ) (hu : 0 < b + m * u) :
      HasDerivAt (fun r => kernel f (z + v * r) (a + l * r) (b + m * r))
        (J (deriv f) (fun s θ => v + l * Real.cos θ - m * Real.cosh s)
          (z + v * u) (a + l * u) (b + m * u)) u := by
    simpa only [J, quad, edge, kernel, one_mul] using
      diff_J f hf₁ hf.2 (fun _ _ => 1) continuous_const z a b v l m u hu
  refine ⟨first t hb, ?_⟩
  have hw : Continuous (Function.uncurry (fun s θ => v + l * Real.cos θ - m * Real.cosh s)) := by
    unfold Function.uncurry
    fun_prop
  simp only [pow_two]
  apply (diff_J (deriv f) hf₂ (jets_deriv_zero f hf) _ hw z a b v l m t hb).congr_of_eventuallyEq
  have hcont : Continuous (fun u : ℝ => b + m * u) := by fun_prop
  have hpos : ∀ᶠ u in 𝓝 t, 0 < b + m * u := (isOpen_lt continuous_const hcont).mem_nhds hb
  exact hpos.mono fun u hu => (first u hu).deriv

theorem jets_time (f : ℝ → ℝ) (hf : Causal f) (a b c t : ℝ) (hb : 0 < b) :
    ∃ v : ℝ, jet (fun u => kernel f (c * u) a b) t v (c ^ 2 * jtt f (c * t) a b) := by
  have h := jets_affine f hf 0 a b c 0 0 t (by simpa using hb)
  have hscale : J (deriv (deriv f)) (fun _ _ => c ^ 2) (c * t) a b =
      c ^ 2 * jtt f (c * t) a b := by
    simp only [jtt, J, quad, one_mul, intervalIntegral.integral_const_mul]
  simp only [zero_mul, zero_add, add_zero, sub_zero, hscale] at h
  exact ⟨_, h⟩

theorem jets_inc (f : ℝ → ℝ) (hf : Causal f) (z a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    radial (fun u => kernel f z u b) a (jtt f z a b) := by
  have h := jets_affine f hf z 0 b 0 1 0 a (by simpa using hb)
  simp only [zero_mul, one_mul, zero_add, add_zero, sub_zero] at h
  refine ⟨_, _, h, fun _ => circular_identity f hf z a b hb, ?_⟩
  intro hzero
  subst a
  exact circular_center f hf z b hb

theorem jets_out (f : ℝ → ℝ) (hf : Causal f) (z a b : ℝ) (hb : 0 < b) :
    radial (fun u => kernel f z a u) b (jtt f z a b) := by
  have h := jets_affine f hf z a 0 0 0 1 b (by simpa using hb)
  simp only [zero_mul, one_mul, zero_add, add_zero, zero_sub, neg_sq] at h
  exact ⟨_, _, h, fun _ => hyperbolic_identity f hf z a b hb,
    fun hzero => (hb.ne' hzero).elim⟩

lemma cart_comp {g f d : ℝ → ℝ} {x v w a : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (d t) t)
    (hd : HasDerivAt d a x) (hg : jet g (f x) v w)
    (hnear : ∀ᶠ u in 𝓝 (f x), DifferentiableAt ℝ g u) :
    twiceAt (g ∘ f) x ∧
      deriv (deriv (g ∘ f)) x = w * d x * d x + v * a := by
  have hfx := hf.self_of_nhds
  have heq : deriv (g ∘ f) =ᶠ[𝓝 x] (deriv g ∘ f) * d := by
    filter_upwards [hf, hfx.continuousAt.eventually hnear] with t ht hgt
    exact (hgt.hasDerivAt.comp t ht).deriv
  have h₂ := ((hg.2.comp x hfx).mul hd).congr_of_eventuallyEq heq
  rw [Function.comp_apply, hg.1.deriv] at h₂
  exact ⟨⟨(hg.1.comp x hfx).differentiableAt, h₂.differentiableAt⟩, h₂.deriv⟩

lemma cart_axis {g : ℝ → ℝ} (x y : ℝ) {r v w : ℝ}
    (hr : 0 < r) (he : Real.sqrt (x ^ 2 + y ^ 2) = r)
    (hg : jet g r v w) (hnear : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ g u) :
    twiceAt (fun t => g (Real.sqrt (t ^ 2 + y ^ 2))) x ∧
      deriv (deriv (fun t => g (Real.sqrt (t ^ 2 + y ^ 2)))) x =
        w * (x / r) * (x / r) + v * ((r - x * (x / r)) / r ^ 2) := by
  subst r
  let f := fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2)
  have hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (t / f t) t := by
    have hc : ContinuousAt (fun t : ℝ => t ^ 2 + y ^ 2) x := by fun_prop
    filter_upwards [hc.eventually_ne (Real.sqrt_pos.mp hr).ne'] with t ht
    have h := ((hasDerivAt_pow 2 t).add_const (y ^ 2)).sqrt ht
    simpa [f, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
  have hd := (hasDerivAt_id' x).fun_div hf.self_of_nhds hr.ne'
  rw [one_mul] at hd
  exact cart_comp (d := fun t => t / f t) hf hd hg hnear

theorem cart_laplace (g : ℝ → ℝ) (x y q : ℝ)
    (h : radial g (Real.sqrt (x ^ 2 + y ^ 2)) q)
    (hnear : ∀ᶠ u in 𝓝 (Real.sqrt (x ^ 2 + y ^ 2)), DifferentiableAt ℝ g u) :
    twiceAt (fun ξ => g (Real.sqrt (ξ ^ 2 + y ^ 2))) x ∧
    twiceAt (fun η => g (Real.sqrt (x ^ 2 + η ^ 2))) y ∧
    deriv (deriv (fun ξ => g (Real.sqrt (ξ ^ 2 + y ^ 2)))) x +
      deriv (deriv (fun η => g (Real.sqrt (x ^ 2 + η ^ 2)))) y = q := by
  set r := Real.sqrt (x ^ 2 + y ^ 2) with hr
  obtain ⟨v, w, hg, hpos, hzero⟩ := h
  have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  rcases hrn.eq_or_lt with h0 | hp
  · obtain ⟨_, hq, heven⟩ := hzero h0.symm
    rw [← h0] at hg hrsq
    obtain ⟨hx, hy⟩ : x = 0 ∧ y = 0 := by
      simpa only [sq, zero_mul, mul_self_add_mul_self_eq_zero] using hrsq.symm
    subst x y
    have habs : (fun t => g |t|) = g := by
      funext t
      rcases abs_choice t with ht | ht
      · rw [ht]
      · rw [ht, heven]
    have ht : twiceAt g 0 := ⟨hg.1.differentiableAt, hg.2.differentiableAt⟩
    simp only [zero_pow two_ne_zero, add_zero, zero_add, Real.sqrt_sq_eq_abs, habs]
    exact ⟨ht, ht, by rw [hg.2.deriv, hq, two_mul]⟩
  · obtain ⟨hx, hxx⟩ := cart_axis x y hp hr.symm hg hnear
    obtain ⟨hy, hyy⟩ := cart_axis y x hp (by rw [add_comm, hr]) hg hnear
    have hswap : (fun t => g (Real.sqrt (x ^ 2 + t ^ 2))) =
        (fun t => g (Real.sqrt (t ^ 2 + x ^ 2))) := by
      funext t
      rw [add_comm]
    rw [hswap]
    refine ⟨hx, hy, ?_⟩
    rw [hxx, hyy]
    field_simp
    linear_combination (w * r - v) * hrsq.symm - r ^ 2 * hpos hp

theorem pu_exists : ∃ f : ℝ → ℝ, Causal f ∧ ∀ z : ℝ, 0 < z → z < 1 → 0 < f z := by
  exact ⟨expNegInvGlue, ⟨expNegInvGlue.contDiff (n := 2),
    fun _ hz => expNegInvGlue.zero_of_nonpos hz⟩,
    fun _ hz _ => expNegInvGlue.pos_of_pos hz⟩

lemma pu_arg_le (z a b s θ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    z + a * Real.cos θ - b * Real.cosh s ≤ z + a - b :=
  sub_le_sub (add_le_add le_rfl (mul_le_of_le_one_right ha (Real.cos_le_one θ)))
    (le_mul_of_one_le_right hb.le (Real.one_le_cosh s))

theorem pu_zero (f : ℝ → ℝ) (hf : Causal f) (z a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (h : z + a ≤ b) : kernel f z a b = 0 := by
  have hz (s θ : ℝ) : f (z + a * Real.cos θ - b * Real.cosh s) = 0 :=
    hf.2 _ ((pu_arg_le z a b s θ ha hb).trans (sub_nonpos.mpr h))
  simp only [kernel, hz, intervalIntegral.integral_zero]

theorem pu_pos (f : ℝ → ℝ) (hf : Causal f) (hp : ∀ u : ℝ, 0 < u → u < 1 → 0 < f u)
    (z a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hl : b < z + a) (hu : z + a < b + 1) :
    0 < kernel f z a b := by
  let g (s θ : ℝ) := f (z + a * Real.cos θ - b * Real.cosh s)
  have hc : Continuous (Function.uncurry g) := by
    have hcf := hf.1.continuous
    dsimp only [Function.uncurry, g]
    fun_prop
  have hlt : z + a - b < 1 := by rwa [sub_lt_iff_lt_add, add_comm (1 : ℝ)]
  have hn (s θ : ℝ) : 0 ≤ g s θ := by
    rcases le_or_gt (z + a * Real.cos θ - b * Real.cosh s) 0 with h | h
    · exact (hf.2 _ h).ge
    · exact (hp _ h ((pu_arg_le z a b s θ ha hb).trans_lt hlt)).le
  have hpos : 0 < g 0 0 := by
    simpa only [g, Real.cos_zero, Real.cosh_zero, mul_one] using
      hp _ (sub_pos.mpr hl) hlt
  have hB : 0 < 1 + (|z| + |a| + 1) / b := by positivity
  unfold kernel
  refine intervalIntegral.integral_pos hB ?_ ?_ ⟨0, left_mem_Icc.mpr hB.le, ?_⟩
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc 0 Real.pi).continuousOn
  · exact fun s _ => intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le (hn s)
  · exact intervalIntegral.integral_pos Real.pi_pos (hc.uncurry_left 0).continuousOn
      (fun θ _ => hn 0 θ) ⟨0, left_mem_Icc.mpr Real.pi_pos.le, hpos⟩

lemma assembleRadialDiff {g : ℝ → ℝ} {r q : ℝ} (h : radial g r q) :
    DifferentiableAt ℝ g r := by
  obtain ⟨_, _, hj, _, _⟩ := h
  exact hj.1.differentiableAt

lemma assembleIncDiff (f : ℝ → ℝ) (hf : Causal f) (z b : ℝ) (hb : 0 < b) :
    Differentiable ℝ (fun u => kernel f z u b) := by
  intro a
  rcases le_or_gt 0 a with ha | ha
  · exact assembleRadialDiff (jets_inc f hf z a b ha hb)
  · -- Evenness at the center gives the other half of a neighborhood of zero.
    obtain ⟨_, _, _, _, hzero⟩ := jets_inc f hf z 0 b le_rfl hb
    have he : (fun u => kernel f z (-u) b) = (fun u => kernel f z u b) :=
      funext (hzero rfl).2.2
    have hd := assembleRadialDiff (jets_inc f hf z (-a) b (neg_nonneg.mpr ha.le) hb)
    rw [← he]
    exact hd.comp a (differentiable_neg a)

lemma assembleWave (g : ℝ → ℝ → ℝ) (c t x y q : ℝ)
    (ht : ∃ v, jet (fun s => g s (Real.sqrt (x ^ 2 + y ^ 2))) t v (c ^ 2 * q))
    (hr : radial (g t) (Real.sqrt (x ^ 2 + y ^ 2)) q)
    (hnear : ∀ᶠ u in 𝓝 (Real.sqrt (x ^ 2 + y ^ 2)), DifferentiableAt ℝ (g t) u) :
    WaveAt c (fun s ξ η => g s (Real.sqrt (ξ ^ 2 + η ^ 2))) t x y := by
  obtain ⟨_, ht₁, ht₂⟩ := ht
  obtain ⟨hx, hy, hlap⟩ := cart_laplace (g t) x y q hr hnear
  exact ⟨⟨ht₁.differentiableAt, ht₂.differentiableAt⟩, hx, hy,
    ht₂.deriv.trans (congrArg (fun z => c ^ 2 * z) hlap.symm)⟩

lemma assembleTwiceNeg {g : ℝ → ℝ} {s : ℝ} (h : twiceAt g s) :
    twiceAt (fun u => -g u) s := by
  refine ⟨h.1.neg, ?_⟩
  rw [deriv.fun_neg']
  exact h.2.neg

lemma assembleWaveNeg {c t x y : ℝ} {u : ℝ → ℝ → ℝ → ℝ} (h : WaveAt c u t x y) :
    WaveAt c (fun s ξ η => -u s ξ η) t x y := by
  obtain ⟨ht, hx, hy, heq⟩ := h
  refine ⟨assembleTwiceNeg ht, assembleTwiceNeg hx, assembleTwiceNeg hy, ?_⟩
  simp only [deriv.fun_neg', heq, ← neg_add, mul_neg]

end OMAWave
open OMAWave

theorem OMA.solution : type_of% @OMA.S_mo_327040.main := by
  refine ⟨pu_exists, ?_⟩
  intro R c hR _hc f hf t x y r
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact assembleWave (fun s u => kernel f (c * s) u R) c t x y (jtt f (c * t) r R)
      (jets_time f hf r R c t hR) (jets_inc f hf (c * t) r R hr hR)
      (Eventually.of_forall (assembleIncDiff f hf (c * t) R hR))
  · intro h
    have hpos : 0 < r := hR.trans h
    have hw := assembleWave (fun s u => kernel f (c * s) R u) c t x y (jtt f (c * t) R r)
      (jets_time f hf R r c t hpos) (jets_out f hf (c * t) R r hpos)
      ((eventually_gt_nhds hpos).mono fun u hu =>
        assembleRadialDiff (jets_out f hf (c * t) R u hu))
    exact assembleWaveNeg hw
  · intro h
    change kernel f (c * t) r R + -kernel f (c * t) R r = 0
    rw [h, add_neg_cancel]
  · exact pu_zero f hf (c * t) r R hr hR
  · intro h hfront
    change -kernel f (c * t) R r = 0
    rw [pu_zero f hf (c * t) R r hR.le (hR.trans_le h) hfront, neg_zero]
  · intro hp
    refine ⟨pu_pos f hf hp (c * t) r R hr hR, ?_⟩
    intro h hl hu
    exact neg_lt_zero.mpr (pu_pos f hf hp (c * t) R r hR.le (hR.trans_le h) hl hu)

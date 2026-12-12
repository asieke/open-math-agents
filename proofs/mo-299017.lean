import OMAStatements.S_mo_299017

/-!
First establish continuity in the row design and the weak prior.
Completing the square gives the Bayes identity, including for every
competitor of finite worst-case risk. Perturbing a maximizing prior by
an atom proves the minimax property without interchanging an infimum
and a supremum formally. Finally, equality with the zero estimator
forces the posterior numerator to vanish at every observation.
-/

open OMA.S_mo_299017 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace GaussianDesign

variable {n m : ℕ} {A : Design n m} {P : Prior n} {r : ℝ} {f : E m → E n}

private lemma bn (x : Ball n) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

private lemma pk (A : Design n m) (x : Ball n) (y : E m) : 0 < density A x y := by
  unfold density
  positivity

private lemma ck {T : Type} [TopologicalSpace T] {a : T → Design n m} {u : T → Ball n}
    {v : T → E m} (ha : Continuous a) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t => density (a t) (u t) (v t) := by
  have h : Continuous fun t => applyRows (a t) (u t) := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
    exact ((continuous_apply i).comp ha).subtype_val.inner hu.subtype_val
  unfold density
  exact ((continuous_const.mul ((hv.sub h).norm.pow 2)).rexp).div_const _

private lemma normK (A : Design n m) (x : Ball n) : (∫ y, density A x y) = 1 := by
  unfold density
  rw [integral_div, integral_sub_right_eq_self
    (fun z : E m => Real.exp (-(1/2 : ℝ) * ‖z‖^2)), GaussianFourier.integral_rexp_neg_mul_sq_norm
    (by norm_num : (0:ℝ) < 1/2)]
  simp only [E, finrank_euclideanSpace, Fintype.card_fin]
  exact div_self (by positivity)

private lemma intK (A : Design n m) (x : Ball n) : Integrable (density A x) := by
  by_contra h
  exact one_ne_zero ((normK A x).symm.trans (integral_undef h))

private lemma rows_sq (A : Design n m) (x : Ball n) : ‖applyRows A x‖^2 ≤ m := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖⟪(A i).val,x.val⟫‖ ^ 2 ≤ 1
      exact pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
        (mul_le_one₀ (bn _) (norm_nonneg _) (bn _)))
    _ = _ := by simp

private def major (y : E m) : ℝ :=
  (4 * Real.exp ((m:ℝ) / 2) / (Real.pi / (1/2)) ^ ((m : ℝ) / 2)) *
    Real.exp (-(1/4 : ℝ) * ‖y‖^2)

private lemma int_major (m : ℕ) : Integrable (major (m := m)) := by
  have h : Integrable (fun y : E m => Real.exp (-(1/4 : ℝ) * ‖y‖^2)) := by
    by_contra hi
    have h₀ := integral_undef hi
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ) < 1/4)] at h₀
    exact (ne_of_gt (by positivity)) h₀
  exact h.const_mul _

private lemma loss_nn (A : Design n m) (f : E m → E n) (x : Ball n) (y : E m) :
    0 ≤ loss A f x y := mul_nonneg (pk _ _ _).le (sq_nonneg _)

private lemma loss_major (A : Design n m) (x : Ball n) (y : E m)
    (hf : ‖f y‖ ≤ 1) : ‖loss A f x y‖ ≤ major y := by
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nn _ _ _ _)]
  have h₀ : ‖x.val - f y‖ ≤ 2 := by linarith [norm_sub_le x.val (f y), bn x]
  have h₁ : ‖y‖^2 ≤ (‖y - applyRows A x‖ + ‖applyRows A x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (y - applyRows A x) (applyRows A x)) 2
  have h₂ : -(1/2:ℝ) * ‖y - applyRows A x‖^2 ≤
      (m:ℝ)/2 + -(1/4:ℝ) * ‖y‖^2 := by
    nlinarith [rows_sq A x, sq_nonneg (‖y - applyRows A x‖ - ‖applyRows A x‖)]
  calc
    _ ≤ density A x y * 4 := mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (x.val - f y)]) (pk _ _ _).le
    _ ≤ Real.exp ((m:ℝ)/2 + -(1/4:ℝ)*‖y‖^2) /
        (Real.pi / (1/2)) ^ ((m : ℝ) / 2) * 4 := by
      unfold density
      gcongr
    _ = _ := by rw [Real.exp_add]; unfold major; ring

private lemma int_c {F : Type} [NormedAddCommGroup F] (P : Prior n) {g : Ball n → F}
    (hg : Continuous g) : Integrable g (P : Measure (Ball n)) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- Weak convergence handles the fixed integrand. Uniform convergence
-- on the compact input ball controls the moving part.
private lemma ci {T : Type} [TopologicalSpace T] {B : T → Prior n}
    (hB : Continuous B) (g : T → Ball n → ℝ) (hg : Continuous (Function.uncurry g)) :
    Continuous fun t => ∫ x, g t x ∂(B t : Measure (Ball n)) := by
  let G : T → C(Ball n, ℝ) := fun t => ⟨g t, hg.comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hg
  rw [continuous_iff_continuousAt]
  intro t
  have h₀ := ((ProbabilityMeasure.continuous_integral_continuousMap (G t)).comp hB).tendsto t
  have h₁ : Tendsto (fun u =>
      (∫ x, g u x ∂(B u : Measure (Ball n))) -
      (∫ x, g t x ∂(B u : Measure (Ball n)))) (𝓝 t) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u => ‖G u - G t‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (hG.tendsto t))
    intro u
    change ‖(∫ x, G u x ∂(B u : Measure (Ball n))) - (∫ x, G t x ∂(B u : Measure (Ball n)))‖ ≤ _
    rw [← integral_sub (int_c (B u) (G u).continuous) (int_c (B u) (G t).continuous)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have H := integral_mono ((int_c (B u) (G u - G t).continuous).norm)
      (integrable_const ‖G u - G t‖) (fun x => (G u - G t).norm_coe_le_norm x)
    simp only [integral_const, probReal_univ, one_smul] at H; exact H
  change Tendsto (fun u => ∫ x, g t x ∂(B u : Measure (Ball n))) (𝓝 t)
    (𝓝 (∫ x, g t x ∂(B t : Measure (Ball n)))) at h₀
  have H := h₁.add h₀
  simp only [sub_add_cancel, zero_add] at H; exact H

private lemma ev_pos (A : Design n m) (P : Prior n) (y : E m) : 0 < evidence A P y := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (pk A _ y).le)
    (int_c P (ck continuous_const continuous_id continuous_const))).mpr
  simp [Function.support, (pk A _ y).ne']

private lemma cm {T : Type} [TopologicalSpace T] {a : T → Design n m}
    {b : T → Prior n} {v : T → E m} (ha : Continuous a) (hb : Continuous b)
    (hv : Continuous v) : Continuous fun t => evidence (a t) (b t) (v t) :=
  ci hb _ (ck (ha.comp continuous_fst) continuous_snd (hv.comp continuous_fst))

private lemma ce {T : Type} [TopologicalSpace T] {a : T → Design n m}
    {b : T → Prior n} {v : T → E m} (ha : Continuous a) (hb : Continuous b)
    (hv : Continuous v) : Continuous fun t => estimate (a t) (b t) (v t) := by
  unfold estimate
  apply Continuous.smul ((cm ha hb hv).inv₀ fun _ => (ev_pos _ _ _).ne')
  suffices H : ∀ i : Fin n, Continuous fun t => EuclideanSpace.proj i
      (∫ x, density (a t) x (v t) • x.val ∂(b t : Measure (Ball n))) by
    exact (PiLp.continuous_toLp _ _).comp (continuous_pi H)
  intro i
  have hint t : Integrable (fun x => density (a t) x (v t) • x.val) (b t : Measure (Ball n)) :=
    int_c _ ((ck continuous_const continuous_id continuous_const).smul continuous_subtype_val)
  simp_rw [← (EuclideanSpace.proj i).integral_comp_comm (hint _)]
  refine ci hb _ ?_
  exact (EuclideanSpace.proj i).continuous.comp
    ((ck (ha.comp continuous_fst) continuous_snd (hv.comp continuous_fst)).smul
      continuous_snd.subtype_val)

private lemma en (A : Design n m) (P : Prior n) (y : E m) :
    ‖estimate A P y‖ ≤ 1 := by
  rw [estimate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ev_pos A P y))]
  apply inv_mul_le_iff₀ (ev_pos _ _ _) |>.mpr
  rw [mul_one]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H : Continuous (fun x => density A x y) :=
    ck continuous_const continuous_id continuous_const
  refine integral_mono (int_c P (H.smul continuous_subtype_val)).norm (int_c P H) ?_
  intro x
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pk _ _ _)]
  exact mul_le_of_le_one_right (pk _ _ _).le (bn _)

private lemma cont_est (A : Design n m) (P : Prior n) : Continuous (estimate A P) :=
  ce continuous_const continuous_const continuous_id

private def risk (A : Design n m) (P : Prior n) (x : Ball n) :=
  ∫ y, loss A (estimate A P) x y

private lemma cont_risk {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {a : T → Design n m} {b : T → Prior n} {u : T → Ball n}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    Continuous fun t => risk (a t) (b t) (u t) := by
  refine continuous_of_dominated ?_ ?_ (int_major m) ?_
  · intro t
    exact ((ck continuous_const continuous_const continuous_id).mul
      ((continuous_const.sub (cont_est _ _)).norm.pow 2)).aestronglyMeasurable
  · exact fun t => Eventually.of_forall fun y => loss_major _ _ _ (en _ _ _)
  · exact Eventually.of_forall fun y => (ck ha hu continuous_const).mul
      ((hu.subtype_val.sub (ce ha hb continuous_const)).norm.pow 2)

private lemma cont_score (n m : ℕ) :
    Continuous fun z : Design n m × Prior n => score z.1 z.2 :=
  ci continuous_snd _ (cont_risk continuous_fst.fst continuous_fst.snd continuous_snd)

private lemma bounded_est (A : Design n m) (P : Prior n) : bounds A (estimate A P) 4 := by
  refine ⟨(cont_est A P).measurable, fun x => ?_⟩
  have hci : Integrable (loss A (estimate A P) x) := by
    apply (int_major m).mono'
    · exact ((ck continuous_const continuous_const continuous_id).mul
        ((continuous_const.sub (cont_est _ _)).norm.pow 2)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => loss_major _ _ _ (en _ _ _)
  refine ⟨hci, ?_⟩
  calc
    _ ≤ ∫ y, density A x y * 4 := by
      refine integral_mono hci ((intK A x).mul_const 4) ?_
      intro y
      apply mul_le_mul_of_nonneg_left _ (pk _ _ _).le
      have hx : ‖x.val - estimate A P y‖ ≤ 2 := by
        linarith [norm_sub_le x.val (estimate A P y), bn x, en A P y]
      nlinarith [norm_nonneg (x.val - estimate A P y)]
    _ = _ := by rw [integral_mul_const, normK, one_mul]

private lemma bounded_zero (A : Design n m) : bounds A (fun _ => 0) 1 := by
  refine ⟨measurable_const, fun x => ⟨(intK A x).mul_const _, ?_⟩⟩
  simp only [loss, sub_zero, integral_mul_const, normK, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (bn x)

private lemma joint (P : Prior n) (h : bounds A f r) :
    Integrable (Function.uncurry (loss A f)) ((P : Measure (Ball n)).prod volume) := by
  have hm : Measurable (Function.uncurry (loss A f)) := by
    exact (ck continuous_const continuous_fst continuous_snd).measurable.mul
      ((measurable_fst.subtype_val.sub (h.1.comp measurable_snd)).norm.pow_const 2)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (h.2 x).1, ?_⟩
  apply (integrable_const r).mono'
  · exact hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (loss_nn _ _ _ _)]
    rw [abs_of_nonneg (integral_nonneg (loss_nn A f x))]
    exact (h.2 x).2

private def avg (A : Design n m) (f : E m → E n) (P : Prior n) :=
  ∫ x, (∫ y, loss A f x y) ∂(P : Measure (Ball n))

private lemma avg_le (P : Prior n) (h : bounds A f r) : avg A f P ≤ r := by
  have H := integral_mono (joint P h).integral_prod_left (integrable_const r) (fun x => (h.2 x).2)
  simp only [integral_const, probReal_univ, one_smul] at H; exact H

private def point (A : Design n m) (P : Prior n) (y : E m) (z : E n) : ℝ :=
  ∫ x, density A x y * ‖x.val - z‖^2 ∂(P : Measure (Ball n))

-- Complete the square conditional on a fixed observed y.
private lemma point_eq (A : Design n m) (P : Prior n) (y : E m) (z : E n) :
    point A P y z = point A P y 0 +
      evidence A P y * (‖z‖^2 - 2 * ⟪z,estimate A P y⟫) := by
  let g := fun x : Ball n => density A x y
  have hg : Continuous g := ck continuous_const continuous_id continuous_const
  have hsm : Integrable (fun x : Ball n => g x • x.val) (P : Measure (Ball n)) :=
    int_c P (hg.smul continuous_subtype_val)
  have h₀ := int_c P (hg.mul (continuous_subtype_val.norm.pow 2))
  have h₁ := (int_c P hg).mul_const (‖z‖^2)
  have h₂ := (int_c P (continuous_const.inner (hg.smul continuous_subtype_val) :
    Continuous fun x => ⟪z,g x • x.val⟫)).const_mul 2
  have hfun (x : Ball n) : density A x y * ‖x.val - z‖ ^ 2 =
      g x * ‖x.val‖^2 + g x * ‖z‖^2 - 2 * ⟪z,g x • x.val⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x.val z]
    unfold g
    ring
  unfold point
  simp only [hfun, sub_zero]
  erw [integral_sub (h₀.add h₁) h₂, integral_add h₀ h₁, integral_mul_const, integral_const_mul,
    integral_inner hsm, estimate, real_inner_smul_right]
  have hpos := (ev_pos A P y).ne'
  change _ + evidence A P y * _ - _ = _
  simp only [Pi.mul_apply, Pi.pow_apply, g]
  field_simp
  ring

private lemma gap (A : Design n m) (P : Prior n) (y : E m) (z : E n) :
    point A P y z = point A P y (estimate A P y) +
      evidence A P y * ‖z - estimate A P y‖^2 := by
  rw [point_eq, point_eq A P y (estimate A P y), real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

private lemma excess (P : Prior n) (h : bounds A f r) :
    Integrable (fun y => evidence A P y * ‖f y - estimate A P y‖^2) ∧
      (∫ y, evidence A P y * ‖f y - estimate A P y‖^2) = avg A f P - score A P := by
  have ha := joint P h
  have hb := joint P (bounded_est A P)
  have hfun : (fun y => evidence A P y * ‖f y - estimate A P y‖^2) =
      (fun y => point A P y (f y) - point A P y (estimate A P y)) := by
    ext y
    rw [gap]
    ring
  rw [hfun]
  refine ⟨ha.integral_prod_right.sub hb.integral_prod_right, ?_⟩
  unfold avg score
  rw [integral_integral_swap ha, integral_integral_swap hb]
  exact integral_sub ha.integral_prod_right hb.integral_prod_right

private lemma bayes (P : Prior n) (h : bounds A f r) : score A P ≤ avg A f P := by
  apply sub_nonneg.mp
  rw [← (excess P h).2]
  exact integral_nonneg fun _ => mul_nonneg (ev_pos _ _ _).le (sq_nonneg _)

private lemma upper (A : Design n m) (P : Prior n) : score A P ≤ 1 :=
  (bayes P (bounded_zero A)).trans (avg_le P (bounded_zero A))

private lemma le_val (A : Design n m) (P : Prior n) : score A P ≤ value A :=
  le_ciSup (show BddAbove (Set.range (score A)) from
    ⟨1, forall_mem_range.mpr (upper A)⟩) P

private def zeroX (n : ℕ) : Ball n := ⟨0, by simp⟩

private lemma p_ne (n : ℕ) : Nonempty (Prior n) := ⟨⟨Measure.dirac (zeroX n), inferInstance⟩⟩

private lemma d_ne (n m : ℕ) : Nonempty (Design n m) := ⟨fun _ => zeroX _⟩

private lemma attains (A : Design n m) : ∃ P, score A P = value A := by
  have := p_ne n
  obtain ⟨P,_,hP⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((cont_score n m).comp (continuous_const (y := A) |>.prodMk continuous_id)).continuousOn
  exact ⟨P, le_antisymm (le_val _ _) (ciSup_le fun Q => hP (Set.mem_univ Q))⟩

private lemma cv (n m : ℕ) : Continuous (value (n := n) (m := m)) := by
  have := p_ne n
  let F : Design n m → C(Prior n, ℝ) := fun B =>
    ⟨score B,(cont_score n m).comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ (cont_score n m)
  have hb (A B : Design n m) : value A - value B ≤ ‖F A - F B‖ := by
    obtain ⟨P,hp⟩ := attains A
    rw [← hp]
    refine (sub_le_sub_left (le_val B P) _).trans ?_
    exact (le_abs_self _).trans ((F A - F B).norm_coe_le_norm P)
  rw [continuous_iff_continuousAt]
  intro A
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp (hF.tendsto A))
  intro B
  rw [Real.norm_eq_abs, abs_le]
  have h := hb A B
  rw [norm_sub_rev] at h
  exact ⟨by linarith, hb B A⟩

private lemma best (n m : ℕ) : ∃ A : Design n m, value A = optimum n m ∧
    ∀ B : Design n m, optimum n m ≤ value B := by
  have := d_ne n m
  obtain ⟨A,_,hA⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (cv n m).continuousOn
  have hl (B : Design n m) : value A ≤ value B := hA (Set.mem_univ B)
  have hb : BddBelow (Set.range (value (n := n) (m := m))) :=
    ⟨value A, forall_mem_range.mpr hl⟩
  exact ⟨A, le_antisymm (le_ciInf hl) (ciInf_le hb _), fun B => ciInf_le hb _⟩

private def t (k : ℕ) := 1 / ((k:ℝ) + 1)

private lemma tp (k) : 0 < t k := by unfold t; positivity

private lemma tm (k) : 0 ≤ 1 - t k := sub_nonneg.mpr (div_le_self zero_le_one
  (le_add_of_nonneg_left (Nat.cast_nonneg k)))

private def shiftP (P : Prior n) (x : Ball n) (k : ℕ) : Prior n :=
  ⟨ENNReal.ofReal (1 - t k) • (P : Measure (Ball n)) +
    ENNReal.ofReal (t k) • Measure.dirac x, ⟨by
      simp [← ENNReal.ofReal_add (tm k) (tp k).le]⟩⟩

private lemma shift_int (P : Prior n) (x : Ball n) (k : ℕ) {g : Ball n → ℝ} (hg : Continuous g) :
    (∫ u, g u ∂(shiftP P x k : Measure (Ball n))) =
      (1 - t k) * (∫ u, g u ∂(P : Measure (Ball n))) + t k * g x := by
  unfold shiftP
  rw [ProbabilityMeasure.coe_mk,
    integral_add_measure ((int_c P hg).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (f := g) (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (tm _), ENNReal.toReal_ofReal (tp _).le, smul_eq_mul, smul_eq_mul]

private lemma shift_lim (P : Prior n) (x : Ball n) :
    Tendsto (shiftP P x) atTop (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [shift_int P x _ g.continuous]
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const
    (∫ u, g u ∂(P : Measure (Ball n)))
  simpa using H.add (ht.mul_const (g x))

-- Moving probability t from a maximizing prior onto one fixed input
-- compares that input's risk under the new posterior with the value.
private lemma minimax (hp : score A P = value A) : bounds A (estimate A P) (value A) := by
  refine ⟨(cont_est A P).measurable, fun x => ⟨((bounded_est A P).2 x).1, ?_⟩⟩
  have hc : Continuous fun Q => risk A Q x :=
    cont_risk continuous_const continuous_id continuous_const
  refine le_of_tendsto' ((hc.tendsto P).comp (shift_lim P x)) ?_
  intro k
  let Q := shiftP P x k
  have h₀ := bayes P (bounded_est A Q)
  rw [hp] at h₀
  have H := le_val A Q
  have he : score A Q = (1 - t k) * avg A (estimate A Q) P + t k * risk A Q x :=
    shift_int P x k (g := risk A Q) (cont_risk continuous_const continuous_const continuous_id)
  rw [he] at H
  change risk A Q x ≤ value A
  apply le_of_mul_le_mul_left _ (tp k)
  linarith [mul_le_mul_of_nonneg_left h₀ (tm k)]

private lemma bound_iff (A : Design n m) (r : ℝ) :
    (∃ f, bounds A f r) ↔ value A ≤ r := by
  obtain ⟨P,hp⟩ := attains A
  constructor
  · rintro ⟨f,h⟩
    rw [← hp]
    exact (bayes P h).trans (avg_le P h)
  · intro h
    have H := minimax hp
    exact ⟨_, H.1, fun x => ⟨(H.2 x).1, (H.2 x).2.trans h⟩⟩

private lemma vle (A : Design n m) : value A ≤ 1 := (bound_iff A _).mp ⟨_,bounded_zero A⟩

private lemma dense_score {R : ℕ → Prior n} (hR : DenseRange R) (A : Design n m) :
    value A = ⨆ j, score A (R j) := by
  have hb : BddAbove (Set.range fun j => score A (R j)) :=
    ⟨1, forall_mem_range.mpr fun _ => upper _ _⟩
  obtain ⟨P,hp⟩ := attains A
  refine le_antisymm ?_ (ciSup_le fun _ => le_val A _)
  rw [← hp]
  have hc : Continuous (score A) :=
    (cont_score n m).comp (continuous_const.prodMk continuous_id)
  exact hR.induction_on (p := fun Q => score A Q ≤ ⨆ j, score A (R j)) P
    (isClosed_le hc continuous_const) (fun j => le_ciSup hb j)

private lemma dense_opt {D : ℕ → Design n m} (hD : DenseRange D) :
    optimum n m = ⨅ i, value (D i) := by
  obtain ⟨A,hA,hmin⟩ := best n m
  have hb : BddBelow (Set.range fun j => value (D j)) :=
    ⟨optimum n m, forall_mem_range.mpr fun _ => hmin _⟩
  refine le_antisymm (le_ciInf fun _ => hmin _) ?_
  rw [← hA]
  exact hD.induction_on (p := fun B => (⨅ i, value (D i)) ≤ value B) A
    (isClosed_le continuous_const (cv n m)) (fun i => ciInf_le hb i)

private def lin (A : Design n m) : E n →ₗ[ℝ] E m where
  toFun := applyRows A
  map_add' x y := by
    ext i
    exact inner_add_right _ _ _
  map_smul' a x := by
    ext i
    exact real_inner_smul_right _ _ _

private lemma vanishing (hp : score A P = 1) (y : E m) :
    (∫ x, density A x y • x.val ∂(P : Measure (Ball n))) = 0 := by
  obtain ⟨hi,he⟩ := excess P (bounded_zero A)
  rw [hp, le_antisymm (avg_le P (bounded_zero A)) (hp ▸ bayes P (bounded_zero A)), sub_self] at he
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun u => mul_nonneg (ev_pos _ _ _).le (sq_nonneg _)) hi).mp he
  have hest : estimate A P =ᵐ[volume] 0 := by
    filter_upwards [hz] with u hu
    change evidence A P u * ‖0 - estimate A P u‖^2 = 0 at hu
    simpa [(ev_pos A P u).ne'] using hu
  have h := congrFun (((cont_est A P).ae_eq_iff_eq volume continuous_const).mp hest) y
  change estimate A P y = 0 at h
  rw [estimate, smul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero (ev_pos _ _ _).ne')

-- Compare the numerator at the two opposite coordinate observations.
-- Their difference dotted with the row is an average of a nonnegative
-- function, strictly positive wherever this signal coordinate is nonzero.
private lemma zero_coordinate (hp : score A P = 1) (i : Fin m) :
    ∀ᵐ x ∂(P : Measure (Ball n)), ⟪(A i).val,x.val⟫ = 0 := by
  let e : E m := EuclideanSpace.single i 1
  let g := fun (y : E m) (x : Ball n) => ⟪(A i).val, density A x y • x.val⟫
  have hg (y : E m) : Integrable (fun x : Ball n => density A x y • x.val)
      (P : Measure (Ball n)) :=
    int_c P ((ck continuous_const continuous_id continuous_const).smul continuous_subtype_val)
  have hi (y) : Integrable (g y) (P : Measure (Ball n)) :=
    int_c P (continuous_const.inner
      ((ck continuous_const continuous_id continuous_const).smul continuous_subtype_val))
  have hzero (y) : (∫ x, g y x ∂(P : Measure (Ball n))) = 0 := by
    unfold g
    rw [integral_inner (hg y), vanishing hp, inner_zero_right]
  have strict (x : Ball n) (hne : ⟪(A i).val,x.val⟫ ≠ 0) : g (-e) x < g e x := by
    have he : ⟪e, applyRows A x.val⟫ = ⟪(A i).val,x.val⟫ := by
      rw [show e = EuclideanSpace.single i 1 from rfl, EuclideanSpace.inner_single_left]
      simp [applyRows]
    unfold g
    rw [real_inner_smul_right, real_inner_smul_right]
    rcases hne.lt_or_gt with hn | hn
    · refine mul_lt_mul_of_neg_right ?_ hn
      unfold density
      apply div_lt_div_of_pos_right _ (by positivity)
      rw [Real.exp_lt_exp, norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left, he]
      linarith
    · refine mul_lt_mul_of_pos_right ?_ hn
      unfold density
      apply div_lt_div_of_pos_right _ (by positivity)
      rw [Real.exp_lt_exp, norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left, he]
      linarith
  have hnn : 0 ≤ g e - g (-e) := by
    intro x
    change 0 ≤ g e x - g (-e) x
    by_cases h : ⟪(A i).val,x.val⟫ = 0
    · simp [g, real_inner_smul_right, h]
    · exact sub_nonneg.mpr (strict x h).le
  have hz := (integral_eq_zero_iff_of_nonneg hnn ((hi e).sub (hi (-e)))).mp
    (show (∫ x, (g e - g (-e)) x ∂(P : Measure (Ball n))) = 0 by
      simp only [Pi.sub_apply, integral_sub (hi e) (hi (-e)), hzero, sub_self])
  filter_upwards [hz] with x hx
  by_contra hn
  exact (sub_pos.mpr (strict x hn)).ne' hx

private lemma strict_val (hin : Function.Injective (applyRows A)) : value A < 1 := by
  obtain ⟨P,hp⟩ := attains A
  by_contra! h
  have H := hp.trans (le_antisymm (vle A) h)
  have hx : ∀ᵐ x ∂(P : Measure (Ball n)), x.val = 0 := by
    filter_upwards [eventually_all.mpr (zero_coordinate H)] with x he
    apply hin
    ext i
    change ⟪_,x.val⟫ = ⟪(A i).val, (0:E n)⟫
    rw [he, inner_zero_right]
  have h₀ : avg A (fun _ => 0) P = 0 := by
    unfold avg
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with x hxx
    simp [loss,hxx]
  have hs := bayes P (bounded_zero A)
  linarith

-- Two opposite unit vectors in the nullspace have identical data laws.
private lemma null_case (hni : ¬Function.Injective (applyRows A)) : value A = 1 := by
  obtain ⟨P,hp⟩ := attains A
  have hb := minimax hp
  change ¬Function.Injective (lin A) at hni
  rw [Function.Injective] at hni
  push Not at hni
  obtain ⟨x,y,he,hne⟩ := hni
  let u := ‖x-y‖⁻¹ • (x-y)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, sub_ne_zero.mpr hne]
  let a : Ball n := ⟨u, by simp [hu]⟩
  let b : Ball n := ⟨-u, by simp [hu]⟩
  have hz : lin A u = 0 := by simp [u, map_sub, he]
  have heq : applyRows A b = applyRows A a := by
    change lin A (-u) = lin A u
    rw [map_neg, hz, neg_zero]
  have hbnd (v) : density A a v * 2 ≤
      loss A (estimate A P) a v + loss A (estimate A P) b v := by
    have hd : density A b v = density A a v := by unfold density; rw [heq]
    unfold loss
    rw [hd]
    change _ ≤ density A a v * ‖u - estimate A P v‖^2 + density A a v * ‖-u - estimate A P v‖^2
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pk _ _ _).le
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left, hu]
    nlinarith [sq_nonneg ‖estimate A P v‖]
  have H := integral_mono ((intK A a).mul_const 2) (((hb.2 a).1).add ((hb.2 b).1)) hbnd
  simp only [Pi.add_apply, integral_mul_const, normK, integral_add (hb.2 a).1 (hb.2 b).1] at H
  exact le_antisymm (vle A) (by linarith [(hb.2 a).2, (hb.2 b).2])

private lemma low_rank (A : Design n m) (h : m < n) : value A = 1 := by
  apply null_case
  intro hin
  have H := LinearMap.finrank_le_finrank_of_injective (f := lin A) hin
  simp only [E, finrank_euclideanSpace, Fintype.card_fin] at H
  omega

private lemma ident (h : n ≤ m) : ∃ A : Design n m, Function.Injective (applyRows A) := by
  let A : Design n m := fun i =>
    if hi : i.val < n then
      ⟨EuclideanSpace.single (⟨i.val,hi⟩ : Fin n) 1,
        by simp⟩
    else zeroX n
  refine ⟨A, ?_⟩
  intro x y he
  ext i
  let j : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hh : ⟪(A j).val,x⟫ = ⟪(A j).val,y⟫ :=
    congrArg (fun z : E m => z j) he
  simpa [A, j, i.isLt, EuclideanSpace.inner_single_left] using hh

end GaussianDesign
end

open GaussianDesign

theorem OMA.solution : type_of% @OMA.S_mo_299017.main := by
  intro n m
  have := d_ne n m
  have := p_ne n
  obtain ⟨A,hA,hbest⟩ := best n m
  refine ⟨cont_score n m, cv n m, ?_, ⟨A,hA⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨attains B, fun P hp => ⟨cont_est B P, minimax hp⟩, bound_iff B, vle B,
      ⟨?_,fun hin => strict_val hin⟩⟩
    intro h
    by_contra hn
    exact h.ne (null_case hn)
  · intro B
    rw [bound_iff]
    exact ⟨fun h => le_antisymm h (hbest B), fun h => h.le⟩
  · obtain ⟨D,hD⟩ := TopologicalSpace.exists_dense_seq (Design n m)
    obtain ⟨R,hR⟩ := TopologicalSpace.exists_dense_seq (Prior n)
    exact ⟨D,R,hD,hR⟩
  · intro D R hD hR
    refine ⟨dense_score hR, ?_⟩
    simp_rw [← dense_score hR]
    exact dense_opt hD
  · intro h
    rw [← hA, low_rank A h]
    exact ⟨rfl,bounded_zero⟩
  · intro h
    obtain ⟨B,hB⟩ := ident h
    exact (hbest B).trans_lt (strict_val hB)

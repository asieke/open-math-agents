import OMAStatements.S_mo_78082

/-!
# Two barriers for the scalar TBA equation

Source: https://mathoverflow.net/questions/78082
Credit: @asieke. The plateau question is due to Pavel Safronov following
Al. B. Zamolodchikov. See also A. Fring and C. Korff, Nucl. Phys. B
579 (2000), 617–631, on density approximations.

A truncated quadratic is a supersolution by the arithmetic mean bound.
For a subsolution we square a smaller truncated quadratic and estimate
the harmonic mean. In both directions pairing the two translations
eliminates the first difference. Fourth moments control the errors.
Comparison of ratios of 1+y then gives convergence and uniqueness.
-/

open MeasureTheory Filter Topology Set Real
open OMA.S_mo_78082

noncomputable section
namespace SechBarrier

variable {H M B A a x t c d u v : ℝ} {y z : ℝ → ℝ}

lemma den_pos (t : ℝ) : 0 < density t := div_pos two_pos (mul_pos pi_pos (cosh_pos _))

lemma den_cont : Continuous density := by
  unfold density
  exact continuous_const.div (continuous_const.mul continuous_cosh)
    (fun t => (mul_pos pi_pos (cosh_pos t)).ne')

instance prob : IsProbabilityMeasure kernel := by
  have h : (∫ t in Ioi 0, density t) = 1 := by
    have lim : Tendsto (fun t : ℝ => 4 / π * arctan (exp t)) atTop (𝓝 (4 / π * (π / 2))) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp tendsto_exp_atTop).const_mul _
    have der (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
        HasDerivAt (fun x => 4 / π * arctan (exp x)) (density t) t := by
      convert ((hasDerivAt_arctan (exp t)).comp t (hasDerivAt_exp t)).const_mul (4/π) using 1 <;> try rfl
      unfold density
      rw [cosh_eq, exp_neg]
      have he := exp_pos t
      have hp := pi_pos
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' der (fun t _ => (den_pos t).le) lim,
      exp_zero, arctan_one]
    have hp := pi_pos
    field_simp
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => (den_pos t).le)
    den_cont.aestronglyMeasurable] at h
  rw [isProbabilityMeasure_iff, kernel, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp h

lemma moment_int (n : ℕ) : Integrable (fun t : ℝ => t^n) kernel := by
  rw [kernel, integrable_withDensity_iff_integrable_smul' den_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (den_pos _).le, smul_eq_mul]
  have h : IntegrableOn (fun t : ℝ => t^n * exp (-t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow
      (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (p := 1) one_pos
  apply (h.const_mul (4/π)).mono' (den_cont.mul (continuous_id.pow n)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  change ‖density t * t^n‖ ≤ 4 / π * (t^n * exp (-t))
  rw [Real.norm_of_nonneg (mul_nonneg (den_pos t).le (by positivity))]
  have b : density t ≤ 4 / π * exp (-t) := by
    unfold density
    rw [div_le_iff₀ (mul_pos pi_pos (cosh_pos _)), cosh_eq, exp_neg]
    have he := exp_pos t
    have hp := pi_pos
    field_simp
    nlinarith [sq_nonneg (exp t)]
  nlinarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ t^n by positivity)]

def m (n : ℕ) := ∫ t : ℝ, t^n ∂kernel

lemma m2 : 0 < m 2 := by
  have h : ∀ᵐ t ∂kernel, 0 < t :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [m, integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg t)
    (moment_int 2)]
  have e : Function.support (fun t : ℝ => t^2) =ᵐ[kernel] univ := by
    filter_upwards [h] with t ht
    exact propext ⟨fun _ => mem_univ t, fun _ => pow_ne_zero 2 ht.ne'⟩
  rw [measure_congr e, measure_univ]
  exact one_pos

lemma m4 : 0 ≤ m 4 := integral_nonneg fun _ => by positivity

structure Good (y : ℝ → ℝ) : Prop where
  ct : Continuous y
  nn : ∀ x, 0 ≤ y x
  cap : ∃ M, ∀ x, y x ≤ M

lemma Good.pos (h : Good y) (x : ℝ) : 0 < 1 + y x := by linarith [h.nn x]

lemma Good.pairCont (h : Good y) : Continuous (fun p : ℝ × ℝ => pairLog y p.1 p.2) := by
  unfold pairLog
  exact (((continuous_const.add (h.ct.comp (continuous_fst.add continuous_snd))).log
    (fun p => (h.pos _).ne')).add
    ((continuous_const.add (h.ct.comp (continuous_fst.sub continuous_snd))).log
    (fun p => (h.pos _).ne'))).div_const 2

lemma Good.pairBound (h : Good y) (hM : ∀ x, y x ≤ M) (x t : ℝ) :
    ‖pairLog y x t‖ ≤ M := by
  have w (b : ℝ) : log (1 + y b) ≤ M := by
    linarith [log_le_sub_one_of_pos (h.pos b), hM b]
  have g (b : ℝ) := log_nonneg (show 1 ≤ 1 + y b by linarith [h.nn b])
  rw [Real.norm_eq_abs, abs_le]
  unfold pairLog
  constructor <;> linarith [g (x+t), g (x-t), w (x+t), w (x-t)]

lemma Good.pairInt (h : Good y) (x : ℝ) : Integrable (pairLog y x) kernel := by
  obtain ⟨M,hM⟩ := h.cap
  exact (integrable_const M).mono' (h.pairCont.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (h.pairBound hM x))

lemma step_pos (H : ℝ) (y : ℝ → ℝ) (x : ℝ) : 0 < step H y x := exp_pos _

lemma Good.stepGood (h : Good y) (H : ℝ) : Good (step H y) := by
  obtain ⟨M,hM⟩ := h.cap
  have hc : Continuous (fun x => ∫ t, pairLog y x t ∂kernel) :=
    continuous_of_dominated (F := pairLog y) (fun x => (h.pairInt x).aestronglyMeasurable)
      (fun x => Eventually.of_forall (h.pairBound hM x)) (integrable_const M)
      (Eventually.of_forall fun t => h.pairCont.comp (continuous_id.prodMk continuous_const))
  refine ⟨(hc.sub (continuous_const.mul continuous_cosh)).rexp,
    fun x => (step_pos _ _ _).le, exp M, fun x => ?_⟩
  apply exp_le_exp.mpr
  have k := integral_mono (h.pairInt x) (integrable_const (μ := kernel) M)
    (show pairLog y x ≤ (fun _ => M) from fun t =>
      (le_abs_self _).trans (by simpa using h.pairBound hM x t))
  simp at k
  exact (sub_le_self _ (mul_pos (exp_pos _) (cosh_pos _)).le).trans k

lemma zeroGood : Good (fun _ => 0) :=
  ⟨continuous_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩

lemma iterGood (H : ℝ) (n : ℕ) : Good (approx H n) := by
  induction n with
  | zero => exact zeroGood
  | succ n ih => exact ih.stepGood H

lemma polyInt (u v c : ℝ) :
    Integrable (fun t : ℝ => c + u * t^2 + v * t^4) kernel ∧
    (∫ t : ℝ, c + u * t^2 + v * t^4 ∂kernel) = c + u * m 2 + v * m 4 := by
  have h : Integrable (fun t : ℝ => c + u * t^2) kernel :=
    (integrable_const (μ := kernel) c).add ((moment_int 2).const_mul u)
  refine ⟨h.add ((moment_int 4).const_mul v), ?_⟩
  rw [integral_add h ((moment_int 4).const_mul v), integral_add (integrable_const c)
    ((moment_int 2).const_mul u), integral_const_mul, integral_const_mul]
  simp [m]

/-- Multiplicative comparison before adding back the constant term. -/
lemma compareStep (hy : Good y) (hz : Good z) (hd : 0 ≤ d)
    (h : ∀ x, 1 + y x ≤ (1 + d) * (1 + z x)) (H x : ℝ) :
    step H y x ≤ (1+d) * step H z x := by
  have hp : 0 < 1 + d := by linarith
  have g (b : ℝ) : log (1 + y b) ≤ log (1+d) + log (1 + z b) := by
    rw [← log_mul hp.ne' (hz.pos b).ne']
    exact log_le_log (hy.pos b) (h b)
  have k : (∫ t, pairLog y x t ∂kernel) ≤
      ∫ t, log (1+d) + pairLog z x t ∂kernel := by
    refine integral_mono (hy.pairInt x) ((integrable_const _).add (hz.pairInt x)) (fun t => ?_)
    change pairLog y x t ≤ log (1+d) + pairLog z x t
    unfold pairLog
    linarith [g (x+t), g (x-t)]
  rw [integral_add (integrable_const _) (hz.pairInt x)] at k
  simp only [integral_const, probReal_univ, one_smul] at k
  unfold step
  conv_rhs => lhs; rw [← exp_log hp]
  rw [← exp_add, exp_le_exp]
  linarith

lemma stepMono (hy : Good y) (hz : Good z) (h : y ≤ z) (H : ℝ) : step H y ≤ step H z := by
  intro x
  simpa using compareStep hy hz (d := 0) le_rfl (fun b => by simpa using h b) H x

lemma iterSub (H : ℝ) (n : ℕ) : approx H n ≤ step H (approx H n) := by
  induction n with
  | zero => exact fun x => (step_pos _ _ _).le
  | succ n ih => exact stepMono (iterGood H n) (iterGood H (n+1)) ih H

lemma iterCap (hz : Good z) (hs : step H z ≤ z) (hc : ∀ x, z x ≤ M)
    (n : ℕ) (x : ℝ) : approx H n x ≤ M := by
  apply le_trans _ (hc x)
  induction n generalizing x with
  | zero => exact hz.nn x
  | succ n ih => exact (stepMono (iterGood H n) hz ih H x).trans (hs x)

def rate (M : ℝ) := M / (1+M)

lemma rateLim (hM : 0 ≤ M) : Tendsto (fun n : ℕ => rate M ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM (by linarith))
    ((div_lt_one (by linarith : 0 < 1+M)).mpr (by linarith))

lemma rateMul (hM : 0 ≤ M) (hx : x ≤ M) : x ≤ rate M * (1+x) := by
  rw [rate, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+M)]
  linarith

lemma subEstimate (hy : Good y) (hs : y ≤ step H y) (hB : 0 ≤ B) (hb : ∀ x, y x ≤ B)
    (hM : 0 ≤ M) (hc : ∀ n x, approx H n x ≤ M) (n : ℕ) (x : ℝ) :
    1 + y x ≤ (1 + B * rate M ^ n) * (1 + approx H n x) := by
  induction n generalizing x with
  | zero => simpa [approx] using hb x
  | succ n ih =>
    have hd : 0 ≤ B * rate M ^ n := by unfold rate; positivity
    have g := (hs x).trans (compareStep hy (iterGood H n) hd ih H x)
    have e := mul_le_mul_of_nonneg_left (rateMul hM (hc (n+1) x)) hd
    rw [approx] at e ⊢
    rw [pow_succ]
    linarith only [g,e]

lemma iterBelow (hz : Good z) (hs : step H z ≤ z) (n : ℕ) : approx H n ≤ z := by
  induction n with
  | zero => exact hz.nn
  | succ n ih => exact le_trans (stepMono (iterGood H n) hz ih H) hs

lemma subLe (hy : Good y) (hs : y ≤ step H y) (hz : Good z) (ht : step H z ≤ z) : y ≤ z := by
  obtain ⟨B,hb⟩ := hy.cap
  obtain ⟨M,hc⟩ := hz.cap
  have hB := (hy.nn 0).trans (hb 0)
  have hM := (hz.nn 0).trans (hc 0)
  intro x
  have h : Tendsto (fun n : ℕ => (1 + B * rate M ^ n) * (1 + z x)) atTop (𝓝 (1+z x)) := by
    simpa using (((rateLim hM).const_mul B).const_add 1).mul_const (1+z x)
  apply le_of_add_le_add_left (a := (1:ℝ))
  apply ge_of_tendsto h
  filter_upwards with n
  refine (subEstimate hy hs hB hb hM (iterCap hz ht hc) n x).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (iterBelow hz ht n x) _)
    (by unfold rate; positivity)

/-- Obtaining the fixed point by uniform approximation also keeps its continuity. -/
lemma makeSolution (hM : 0 ≤ M) (hc : ∀ n x, approx H n x ≤ M) :
    ∃ y, Solves H y ∧ ∀ x, y x ≤ M := by
  let w (x : ℝ) := ⨆ n, approx H n x
  have wb (x : ℝ) : w x ≤ M := ciSup_le (fun n => hc n x)
  have hw (n : ℕ) (x : ℝ) : approx H n x ≤ w x :=
    le_ciSup (f := fun k => approx H k x) ⟨M, by rintro _ ⟨k,rfl⟩; exact hc k x⟩ n
  have est (n : ℕ) (x : ℝ) :
      1 + w x ≤ (1 + M * rate M ^ n) * (1 + approx H n x) := by
    rw [← le_sub_iff_add_le']
    apply ciSup_le
    intro k
    rw [le_sub_iff_add_le']
    exact subEstimate (iterGood H k) (iterSub H k) hM (hc k) hM hc n x
  have uni : TendstoUniformly (approx H) w atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have h : Tendsto (fun n : ℕ => M * rate M ^ n * (1+M)) atTop (𝓝 0) := by
      simpa using ((rateLim hM).const_mul M).mul_const (1+M)
    filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn x
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hw n x))]
    apply lt_of_le_of_lt _ hn
    have g := mul_le_mul_of_nonneg_left (hc n x)
      (show 0 ≤ M * rate M^n by unfold rate; positivity)
    linarith only [est n x, g]
  have hwg : Good w := ⟨uni.continuous (Eventually.of_forall fun n =>
    (iterGood H n).ct).frequently, hw 0, M, wb⟩
  have eq : w = step H w := by
    ext x
    apply le_antisymm
    · apply ciSup_le
      exact fun n => (iterSub H n x).trans (stepMono (iterGood H n) hwg (hw n) H x)
    · have h : Tendsto (fun n : ℕ => (1 + M * rate M ^ n) * w x) atTop (𝓝 (w x)) := by
        simpa using (((rateLim hM).const_mul M).const_add 1).mul_const (w x)
      apply ge_of_tendsto h
      filter_upwards with n
      refine (compareStep hwg (iterGood H n) (d := M * rate M ^ n)
        (by unfold rate; positivity) (est n) H x).trans ?_
      exact mul_le_mul_of_nonneg_left (hw (n+1) x) (by unfold rate; positivity)
  refine ⟨w, ⟨hwg.ct, ?_, hwg.cap, eq⟩, wb⟩
  intro x
  rw [eq]
  exact step_pos _ _ _

lemma solvesGood (hy : Solves H y) : Good y :=
  ⟨hy.1, fun x => (hy.2.1 x).le, hy.2.2.1⟩

structure Large (H A : ℝ) : Prop where
  one : 1 ≤ H
  ge : 1 ≤ A
  mass : 2 ≤ A * m 2
  far : 2 * (2 + 16 * A * H^2) ≤ exp H
  tail : 16 * A / H^2 * m 4 ≤ 1

lemma Large.hp (h : Large H A) : 0 < H := zero_lt_one.trans_le h.one
lemma Large.ap (h : Large H A) : 0 < A := zero_lt_one.trans_le h.ge

lemma largeEnough : ∃ A H₀ : ℝ, 0 < A ∧ 0 < H₀ ∧ ∀ H, H₀ ≤ H → Large H A := by
  let a := 1 + 2 / m 2
  have h2 := m2
  have h4 := m4
  have ha : 1 ≤ a := by unfold a; exact le_add_of_nonneg_right (by positivity)
  have hpa : 0 < a := zero_lt_one.trans_le ha
  refine ⟨a, 1000 * (1 + a + a * m 4), hpa, by positivity, fun H hH => ?_⟩
  have hh : 1 ≤ H := by nlinarith
  have hp : 0 < H := by linarith
  have hs : 1 ≤ H^2 := by nlinarith
  refine ⟨hh, ha, ?_, ?_, ?_⟩
  · unfold a
    rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · have g := pow_div_factorial_le_exp H hp.le 3
    norm_num at g
    have hx : 24 + 192*a ≤ H := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg H)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < H^2)]
    nlinarith

lemma upperDrive (h : Large H A) (hx : 3*H ≤ |x|) :
    2 + 16 * A * H^2 ≤ exp (-2 * H) * cosh x := by
  have hc : exp |x| / 2 ≤ cosh x := by
    rw [← cosh_abs x, cosh_eq]
    linarith [exp_pos (-|x|)]
  calc
    _ ≤ exp H / 2 := by linarith [h.far]
    _ ≤ exp (-2*H + |x|) / 2 := by gcongr; linarith
    _ = exp (-2*H) * (exp |x| / 2) := by rw [exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (exp_pos _).le

lemma lowerDrive (h : Large H A) (hx : |x| ≤ H) :
    exp (-2*H) * cosh x ≤ 1 / (2 * (1 + H^2)) := by
  have hc : cosh x ≤ exp H := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (abs_le.mp hx).2, exp_le_exp.mpr
      (show -x ≤ H by linarith [(abs_le.mp hx).1])]
  calc
    _ ≤ exp (-2*H) * exp H := mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = 1 / exp H := by rw [← exp_add, show -2*H+H = -H by ring, exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (by nlinarith [h.far, mul_le_mul_of_nonneg_right h.ge (sq_nonneg H)])

lemma tangent {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    c * (log b - log c) ≤ b - c := by
  rw [← log_div hb.ne' hc.ne']
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb hc)) hc.le
  rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at a
  linarith

lemma integratePoly (hy : Good y) (x p b c u v : ℝ)
    (h : ∀ t, b * (pairLog y x t - p) ≤ c + u * t^2 + v * t^4) :
    b * ((∫ t, pairLog y x t ∂kernel) - p) ≤ c + u * m 2 + v * m 4 := by
  have le : (∫ t, b * (pairLog y x t - p) ∂kernel) ≤
      (∫ t : ℝ, c + u * t^2 + v * t^4 ∂kernel) :=
    integral_mono (((hy.pairInt x).sub (integrable_const p)).const_mul b) (polyInt u v c).1 h
  rw [integral_const_mul, integral_sub (hy.pairInt x) (integrable_const p), (polyInt u v c).2] at le
  simpa using le

lemma above (hy : Good y) (hc : 0 < c)
    (h : ∀ t, 1 + (y (x+t) + y (x-t))/2 - c ≤ d + u * t^2 + v * t^4)
    (hk : d + u * m 2 + v * m 4 ≤ c * (exp (-2 * H) * cosh x)) :
    step H y x ≤ c := by
  have e := integratePoly hy x (log c) c d u v fun t => by
    unfold pairLog
    linarith only [h t, tangent (hy.pos (x+t)) hc, tangent (hy.pos (x-t)) hc]
  rw [step, ← log_le_log_iff (exp_pos _) hc, log_exp]
  apply le_of_mul_le_mul_left _ hc
  linarith only [e,hk]

def roof (H A x : ℝ) := 1 + A * max 0 (16*H^2 - x^2)

lemma roof_ge (h : Large H A) (x : ℝ) : 1 ≤ roof H A x :=
  le_add_of_nonneg_right (mul_nonneg h.ap.le (le_max_left _ _))

lemma roof_bound (h : Large H A) (x : ℝ) : roof H A x ≤ 1 + 16*A*H^2 := by
  have b : max 0 (16*H^2-x^2) ≤ 16*H^2 := max_le (by positivity) (by nlinarith)
  unfold roof
  linarith only [mul_le_mul_of_nonneg_left b h.ap.le]

lemma roof_good (h : Large H A) : Good (roof H A) :=
  ⟨by unfold roof; fun_prop, fun x => zero_le_one.trans (roof_ge h x), _, roof_bound h⟩

lemma clipped (h : Large H A) (hx : |x| ≤ 3*H) (t : ℝ) :
    roof H A (x+t) ≤ 1 + A * (16*H^2 - (x+t)^2) + (16*A/H^2) * t^4 := by
  have hp := h.hp
  have ha := h.ap
  have e : max 0 (16*H^2 - (x+t)^2) ≤ 16*H^2 - (x+t)^2 + 16/H^2*t^4 := by
    apply max_le _ (le_add_of_nonneg_right (by positivity))
    by_cases ht : |t| ≤ H
    · have b : |x+t| ≤ 4*H := by linarith [abs_add_le x t]
      have k := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs] at k
      exact add_nonneg (by linarith) (by positivity)
    · have b : |x+t| ≤ 4*|t| := by linarith [abs_add_le x t]
      have k := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs, mul_pow, sq_abs] at k
      have g := pow_le_pow_left₀ hp.le (le_of_not_ge ht) 2
      rw [sq_abs] at g
      have q : 16*t^2 ≤ 16/H^2*t^4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < H^2)]
        nlinarith only [mul_le_mul_of_nonneg_right g (sq_nonneg t)]
      nlinarith
  unfold roof
  rw [show 16*A/H^2*t^4 = A * (16/H^2*t^4) by ring]
  linarith only [mul_le_mul_of_nonneg_left e ha.le]

lemma super (h : Large H A) : step H (roof H A) ≤ roof H A := by
  intro x
  rcases le_total |x| (3*H) with hx|hx
  · have hp := zero_lt_one.trans_le (roof_ge h x)
    apply above (roof_good h) hp (d := 1) (u := -A) (v := 16*A/H^2)
    · intro t
      have g := clipped h hx (-t)
      rw [← sub_eq_add_neg, neg_pow, neg_one_pow_eq_pow_mod_two] at g
      norm_num at g
      have b : 1 + A * (16*H^2 - x^2) ≤ roof H A x :=
        add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) h.ap.le) _
      linarith only [clipped h hx t, g, b]
    · exact le_trans (by linarith only [h.mass, h.tail] :
        1 + -A * m 2 + 16*A/H^2*m 4 ≤ 0) (mul_pos hp (mul_pos (exp_pos _) (cosh_pos _))).le
  · apply le_trans _ (roof_ge h x)
    apply above (roof_good h) zero_lt_one (d := 1+16*A*H^2) (u := 0) (v := 0)
    · intro t
      linarith only [roof_bound h (x+t), roof_bound h (x-t)]
    · linarith only [upperDrive h hx]

def bump (H x : ℝ) := max 0 ((H^2-x^2)/H)
def base (H a x : ℝ) := a * bump H x ^ 2

lemma bumpPos (H x : ℝ) : 0 ≤ bump H x := le_max_left _ _

lemma bumpLe (hp : 0 < H) (x : ℝ) : bump H x ≤ H :=
  max_le hp.le ((div_le_iff₀ hp).mpr (by nlinarith))

lemma bumpEq (hp : 0 < H) (hx : |x| ≤ H) : bump H x = (H^2-x^2)/H := by
  have g := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at g
  exact max_eq_right (div_nonneg (sub_nonneg.mpr g) hp.le)

lemma bumpSlope (hp : 0 < H) (x y : ℝ) : bump H x - bump H y ≤ 2 * |y-x| := by
  by_cases hx : |x| ≤ H
  · rw [bumpEq hp hx]
    by_cases hy : |y| ≤ H
    · rw [bumpEq hp hy, ← sub_div, div_le_iff₀ hp]
      have h : |y+x| ≤ 2*H := by linarith [abs_add_le y x]
      have g := mul_le_mul_of_nonneg_left h (abs_nonneg (y-x))
      rw [← abs_mul] at g
      linarith [le_abs_self ((y-x)*(y+x))]
    · have h : H - |x| ≤ |y-x| := by
        linarith [abs_add_le (y-x) x, show y-x+x = y by ring,
          show |y-x+x| = |y| by rw [sub_add_cancel]]
      apply le_trans (sub_le_self _ (bumpPos H y))
      rw [div_le_iff₀ hp]
      nlinarith [sq_nonneg (H-|x|), mul_le_mul_of_nonneg_right h hp.le, sq_abs x]
  · have g := pow_le_pow_left₀ hp.le (le_of_not_ge hx) 2
    rw [sq_abs] at g
    rw [bump, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) hp.le)]
    linarith [bumpPos H y, abs_nonneg (y-x)]

lemma bumpDiff (hp : 0 < H) (x t : ℝ) : (bump H (x+t) - bump H x)^2 ≤ 4*t^2 := by
  have e := bumpSlope hp x (x+t)
  have f := bumpSlope hp (x+t) x
  rw [add_sub_cancel_left] at e
  rw [abs_sub_comm, add_sub_cancel_left] at f
  have b : |bump H (x+t) - bump H x| ≤ 2*|t| :=
    abs_le.mpr ⟨by linarith, f⟩
  have g := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs, mul_pow, sq_abs] at g
  linarith

lemma remainder (ha : 0 < a) (hb : (v-u)^2 ≤ 4*t^2) :
    (a*v^2 - a*u^2)^2 ≤ (32*a*t^2 + 32*a^2*t^4) * (1 + a*v^2) := by
  have h : (v+u)^2 ≤ 8*v^2 + 8*t^2 := by nlinarith [sq_nonneg (3*v-u)]
  have d : (v^2-u^2)^2 ≤ 32*t^2*v^2+32*t^4 := by
    have g := mul_le_mul hb h (sq_nonneg _) (by positivity)
    linarith only [g]
  have g := mul_le_mul_of_nonneg_left d (sq_nonneg a)
  linarith only [g, show 0 ≤ 32*a*t^2 by positivity, show 0 ≤ 32*a^3*t^4*v^2 by positivity]

lemma diffBound (hp : 0 < H) (ha : 0 < a) (hx : |x| ≤ H) (t : ℝ) :
    base H a x - base H a (x+t) ≤
      (4*a*bump H x*x/H)*t + 2*a*t^2 := by
  have e : bump H x - bump H (x+t) ≤ (2*x*t+t^2)/H := by
    rw [bumpEq hp hx]
    have b : (H^2-(x+t)^2)/H ≤ bump H (x+t) := le_max_right _ _
    linarith only [b, show (H^2-x^2)/H - (H^2-(x+t)^2)/H = (2*x*t+t^2)/H by ring]
  have b := bumpPos H x
  have f := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*a*bump H x by positivity)
  have g := mul_le_mul_of_nonneg_right (bumpLe hp x) (show 0 ≤ 2*a*t^2 by positivity)
  unfold base
  have eq : 2*a*bump H x*((2*x*t+t^2)/H) =
      4*a*bump H x*x/H*t + (bump H x*(2*a*t^2))/H := by ring
  have z : bump H x*(2*a*t^2)/H ≤ 2*a*t^2 := (div_le_iff₀ hp).mpr (by linarith)
  linarith only [eq, f, z, mul_nonneg ha.le (sq_nonneg (bump H x - bump H (x+t)))]

lemma meanBound (hp : 0 < H) (ha : 0 < a) (hx : |x| ≤ H) (t : ℝ) :
    (1 + base H a x)^2 / (1 + base H a (x+t)) ≤
      1 + base H a x + (4*a*bump H x*x/H)*t + 34*a*t^2 + 32*a^2*t^4 := by
  have g : 0 < 1 + base H a (x+t) := by unfold base; positivity
  rw [div_le_iff₀ g]
  have e := mul_le_mul_of_nonneg_right (diffBound hp ha hx t) g.le
  unfold base at *
  linarith only [e, remainder ha (bumpDiff hp x t)]

structure Small (a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1
  size : 34*a*m 2 + 32*a^2*m 4 ≤ 1/2

lemma smallEnough : ∃ a, Small a := by
  let b := 2 * (1 + 34*m 2 + 32*m 4)
  have b1 : 1 ≤ b := by unfold b; linarith [m2, m4]
  have bp : 0 < b := zero_lt_one.trans_le b1
  have p : 0 < 1/b := by positivity
  have e := (div_le_self (by norm_num : (0:ℝ) ≤ 1) b1)
  refine ⟨1/b, p, e, ?_⟩
  have bs : (1/b) * (2 * (1 + 34*m 2 + 32*m 4)) = 1 := one_div_mul_cancel bp.ne'
  have k : (1/b)^2 ≤ 1/b := by nlinarith
  linarith only [p, bs, mul_le_mul_of_nonneg_right k m4]

lemma baseLe (hp : 0 < H) (ha : Small a) (x : ℝ) : base H a x ≤ H^2 := by
  have e := pow_le_pow_left₀ (bumpPos H x) (bumpLe hp x) 2
  exact (mul_le_of_le_one_left (sq_nonneg _) ha.le).trans e

lemma baseGood (hp : 0 < H) (ha : Small a) : Good (base H a) := by
  have h := ha.pos
  exact ⟨by unfold base bump; fun_prop, fun x => by unfold base; positivity,
    H^2, baseLe hp ha⟩

lemma oneSided (hp : 0 < H) (ha : Small a) (hx : |x| ≤ H)
    (hw : 0 < base H a x) (t : ℝ) :
    (1 + base H a x)^2 * (log (base H a x) - log (1 + base H a (x+t))) ≤
      -(1 + base H a x) + base H a x *
        (4*a*bump H x*x/H*t + 34*a*t^2 + 32*a^2*t^4) := by
  have g := (baseGood hp ha).pos (x+t)
  have e : log (base H a x) - log (1 + base H a (x+t)) ≤
      base H a x / (1 + base H a (x+t)) - 1 := by
    rw [← log_div hw.ne' g.ne']
    exact log_le_sub_one_of_pos (div_pos hw g)
  have b := mul_le_mul_of_nonneg_left e (sq_nonneg (1 + base H a x))
  have y := mul_le_mul_of_nonneg_left (meanBound hp ha.pos hx t) hw.le
  rw [mul_sub _ _ 1, ← mul_div_assoc, mul_comm (_^2) (base H a x), mul_div_assoc] at b
  linarith only [b,y]

lemma sub (h : Large H A) (ha : Small a) : base H a ≤ step H (base H a) := by
  intro x
  by_cases hw : 0 < base H a x
  · have hx : |x| ≤ H := by
      by_contra! ht
      have e := pow_le_pow_left₀ h.hp.le ht.le 2
      rw [sq_abs] at e
      rw [base, bump, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr e) h.hp.le)] at hw
      norm_num at hw
    let w := base H a x
    have wp : 0 < w := hw
    have uw : 0 < 1+w := by positivity
    have g := integratePoly (baseGood h.hp ha) x (log w) (-((1+w)^2)) (-(1+w))
      (w * (34*a)) (w * (32*a^2)) fun t => by
        have l := oneSided h.hp ha hx hw (-t)
        rw [← sub_eq_add_neg] at l
        unfold w pairLog
        linarith only [l, oneSided h.hp ha hx hw t]
    have small : exp (-2*H) * cosh x * (1+w) ≤ 1/2 := by
      have b := mul_le_mul_of_nonneg_right (lowerDrive h hx) uw.le
      apply b.trans
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (1+H^2))]
      change 1 * (1 + base H a x) ≤ _
      linarith [baseLe h.hp ha x]
    rw [step, ← log_le_log_iff hw (exp_pos _), log_exp]
    apply le_of_mul_le_mul_left _ (pow_pos uw 2)
    change (1+w)^2 * log w ≤ _
    linarith only [g, mul_le_mul_of_nonneg_left ha.size wp.le,
      mul_le_mul_of_nonneg_right small uw.le]
  · exact (le_of_not_gt hw).trans (step_pos _ _ _).le

lemma center (hp : 0 < H) (ha : Small a) (hx : |x| ≤ H/2) :
    a/4 * H^2 ≤ base H a x := by
  have e := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at e
  have g : H/2 ≤ bump H x :=
    le_trans ((le_div_iff₀ hp).mpr (by nlinarith : H/2 * H ≤ H^2-x^2)) (le_max_right _ _)
  unfold base
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g 2) ha.pos.le]

lemma denInt : Integrable density := by
  have w := moment_int 0
  rw [kernel, integrable_withDensity_iff_integrable_smul' den_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at w
  have a : IntegrableOn density (Ioi 0) := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal (den_pos _).le] using w
  have b : IntegrableOn density (Ici 0) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp a
  have e := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
    (Homeomorph.neg ℝ).measurableEmbedding).2 b
  have c : IntegrableOn density (Iic 0) := by
    unfold density
    simpa [Function.comp_def, density] using e
  simpa using a.union c

def shifted (y : ℝ → ℝ) (x c t : ℝ) := (log (1+y t)-c) * density (t-x) / 2

lemma shiftedInt (hy : Good y) (x c : ℝ) : Integrable (shifted y x c) := by
  obtain ⟨M,hM⟩ := hy.cap
  have hh : Continuous (fun t => log (1 + y t) - c) :=
    ((continuous_const.add hy.ct).log (fun t => (hy.pos t).ne')).sub continuous_const
  have k : Integrable (fun t => density (t-x)) := denInt.comp_sub_right x
  refine (k.bdd_mul (c := M+|c|) hh.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)).div_const 2
  rw [Real.norm_eq_abs, abs_le]
  have l := log_nonneg (show 1 ≤ 1+y t by linarith [hy.nn t])
  have w := log_le_sub_one_of_pos (hy.pos t)
  constructor <;> linarith [le_abs_self c, neg_le_abs c, hM t]

def refl (y : ℝ → ℝ) (x c r t : ℝ) := shifted y x c (r+t) + shifted y x c (r-t)

lemma splitAt (hy : Good y) (x c r : ℝ) :
    IntegrableOn (refl y x c r) (Ioi 0) ∧
      (∫ t in Ioi 0, refl y x c r t) = ∫ t, shifted y x c t := by
  have k := shiftedInt hy x c
  have a := k.comp_add_left r
  have b := k.comp_sub_left r
  refine ⟨(a.add b).integrableOn, ?_⟩
  have g := integral_comp_neg_Ioi 0 (fun t => shifted y x c (r+t))
  simp only [neg_zero, ← sub_eq_add_neg] at g
  unfold refl
  rw [integral_add a.integrableOn b.integrableOn, g, ← compl_Ioi,
    integral_add_compl measurableSet_Ioi a, integral_add_left_eq_self]

lemma pivot (hy : Good y) (x c r : ℝ) :
    (∫ t, pairLog y x t ∂kernel) - c = ∫ t in Ioi 0, refl y x c r t := by
  rw [(splitAt hy x c r).2, ← (splitAt hy x c x).2]
  have b : (∫ _ : ℝ, c ∂kernel) = c := by simp
  conv_lhs => rhs; rw [← b]
  rw [← integral_sub (hy.pairInt x) (integrable_const c), kernel,
    integral_withDensity_eq_integral_toReal_smul den_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (den_pos _).le, smul_eq_mul]
  unfold pairLog refl shifted
  rw [add_sub_cancel_left, show x-t-x = -t by ring, show density (-t) = density t by
    simp [density]]
  ring

def Radial (y : ℝ → ℝ) := ∀ u v, |u| ≤ |v| → y v ≤ y u

lemma denRadial : Radial density := by
  intro u v h
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos pi_pos (cosh_pos _))
    (mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr h) pi_pos.le)

lemma logRadial (hy : Good y) (hr : Radial y) : Radial (fun t => log (1+y t)) :=
  fun p q h => log_le_log (hy.pos q) (add_le_add_right (hr p q h) 1)

/-- Reflection in the midpoint compares two convolutions. -/
lemma reflected (hy : Good y) (hr : Radial y) (hu : |u| ≤ |v|) (ht : 0 < t) :
    refl y v 0 ((u+v)/2) t ≤ refl y u 0 ((u+v)/2) t := by
  let r := (u+v)/2
  have e : density (r-t-v) = density (r+t-u) := by
    rw [show r-t-v = -(r+t-u) by unfold r; ring]
    simp only [density, cosh_neg]
  have f : density (r-t-u) = density (r+t-v) := by
    rw [show r-t-u = -(r+t-v) by unfold r; ring]
    simp only [density, cosh_neg]
  change refl y v 0 r t ≤ refl y u 0 r t
  unfold refl shifted
  rw [e,f]
  have g := sq_le_sq.mpr hu
  rcases le_total u v with h|h
  · by_cases hq : u = v
    · subst v
      simp
    have hm : 0 ≤ r := by
      have k := lt_of_le_of_ne h hq
      unfold r
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v-u by linarith),
        show 0 < v-u by linarith]
    have a := logRadial hy hr (r-t) (r+t) (sq_le_sq.mp (by nlinarith))
    have b := denRadial (r+t-v) (r+t-u) (sq_le_sq.mp (by
      unfold r
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]))
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · by_cases hq : v = u
    · subst v
      simp
    have hm : r ≤ 0 := by
      have k := lt_of_le_of_ne h hq
      unfold r
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr k) (show 0 < u+v by linarith)]
    have a := logRadial hy hr (r+t) (r-t) (sq_le_sq.mp (by nlinarith))
    have b := denRadial (r+t-u) (r+t-v) (sq_le_sq.mp (by
      unfold r
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]))
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma radialIter (H : ℝ) (n : ℕ) : Radial (approx H n) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih =>
    intro u v h
    have hy := iterGood H n
    rw [approx, step, step, exp_le_exp]
    refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr h) (exp_pos _).le)
    rw [← sub_le_sub_iff_right (0:ℝ)]
    rw [pivot hy v 0 ((u+v)/2), pivot hy u 0 ((u+v)/2)]
    exact setIntegral_mono_on (splitAt hy _ _ _).1 (splitAt hy _ _ _).1 measurableSet_Ioi
      fun _ ht => reflected hy ih h ht

lemma radialSol (hy : Solves H y) : Radial y := by
  have g := solvesGood hy
  obtain ⟨M,hb⟩ := g.cap
  have hM := (g.nn 0).trans (hb 0)
  have e := hy.2.2.2
  intro u v h
  have lim : Tendsto (fun n : ℕ => (1 + M * rate M ^ n) * (1 + y u)) atTop (𝓝 (1+y u)) := by
    simpa using (((rateLim hM).const_mul M).const_add 1).mul_const (1+y u)
  apply le_of_add_le_add_left (a := (1:ℝ))
  apply ge_of_tendsto lim
  filter_upwards with n
  refine (subEstimate g e.le hM hb hM (iterCap g e.ge hb) n v).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right ((radialIter H n u v h).trans (iterBelow g e.ge n u)) _)
    (by unfold rate; positivity)

lemma denPair (x t : ℝ) : density (t-x) + density (t+x) ≤
    2 * cosh x * density t := by
  have hp := pi_pos
  have h1 := cosh_pos (t-x)
  have h2 := cosh_pos (t+x)
  have h3 := cosh_pos t
  have h4 := cosh_pos x
  have e : cosh (t-x)*cosh (t+x) = cosh t ^ 2 + sinh x ^ 2 := by
    rw [cosh_sub, cosh_add]
    linarith only [congrArg (fun z => z * sinh x ^ 2) (cosh_sq_sub_sinh_sq t),
      congrArg (fun z => cosh t ^ 2 * z) (cosh_sq_sub_sinh_sq x)]
  have f : cosh (t-x)+cosh (t+x) = 2*cosh t*cosh x := by rw [cosh_add, cosh_sub]; ring
  unfold density
  field_simp
  linarith only [congrArg (fun z => z * cosh t) f, congrArg (fun z => 2 * cosh x * z) e,
    show 0 ≤ cosh x * sinh x ^ 2 by positivity]

lemma shiftMean (hy : Good y) (hr : Radial y) (x : ℝ) :
    cosh x * ((∫ t, pairLog y 0 t ∂kernel) - log (1+y 0)) ≤
      (∫ t, pairLog y x t ∂kernel) - log (1+y 0) := by
  let c := log (1+y 0)
  rw [pivot hy 0 c 0, pivot hy x c 0, ← integral_const_mul]
  apply setIntegral_mono_on ((splitAt hy 0 c 0).1.const_mul (cosh x))
    (splitAt hy x c 0).1 measurableSet_Ioi
  intro t _
  have e : y (-t) = y t := le_antisymm (hr _ _ (by simp)) (hr _ _ (by simp))
  have g : log (1+y t) ≤ log (1+y 0) := logRadial hy hr 0 t (by simp)
  have h := mul_le_mul_of_nonpos_left (denPair x t) (sub_nonpos.mpr g)
  have dn (u : ℝ) : density (-u) = density u := by simp only [density, cosh_neg]
  unfold refl shifted
  simp only [zero_add, zero_sub, sub_zero, e, dn, show -t-x = -(t+x) by ring]
  linarith only [h]

lemma flat (hy : Solves H y) (x : ℝ) : 0 ≤ log (y 0) - log (y x) ∧
    log (y 0) - log (y x) ≤ (cosh x - 1) / y 0 := by
  have h := radialSol hy
  have p := hy.2.1 0
  have eq (x : ℝ) : log (y x) =
      (∫ t, pairLog y x t ∂kernel) - exp (-2*H) * cosh x := by
    conv_lhs => arg 1; rw [hy.2.2.2]
    exact log_exp _
  have b : log (1+y 0) - log (y 0) ≤ 1 / y 0 := by
    rw [← log_div (by positivity) p.ne']
    have e := log_le_sub_one_of_pos (show 0 < (1+y 0)/y 0 by positivity)
    rw [add_div, div_self p.ne'] at e ⊢
    linarith
  have q := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (one_le_cosh x))
  refine ⟨sub_nonneg.mpr (log_le_log (hy.2.1 x) (h 0 x (by simp))), ?_⟩
  rw [eq 0, cosh_zero] at q ⊢
  rw [eq x]
  rw [← mul_div_assoc] at q
  simp only [mul_one] at q
  linarith only [q, shiftMean (solvesGood hy) h x]


end SechBarrier
end

open SechBarrier

theorem OMA.solution : type_of% @OMA.S_mo_78082.main := by
  obtain ⟨A,H₀,hA,h₀,h⟩ := largeEnough
  obtain ⟨a,ha⟩ := smallEnough
  have p := ha.pos
  refine ⟨a/4, 1+16*A, H₀, by positivity, by positivity, h₀, fun H hH => ?_⟩
  have l := h H hH
  let M := (1+16*A)*H^2
  have mp : 0 ≤ M := by unfold M; positivity
  have b (x : ℝ) : roof H A x ≤ M := by
    unfold M
    nlinarith [roof_bound l x, l.one]
  have k := iterCap (roof_good l) (super l) b
  obtain ⟨y,hy,hb⟩ := makeSolution mp k
  have g := solvesGood hy
  have e := hy.2.2.2
  refine ⟨y, hy, ?_, hb, ?_, radialSol hy, flat hy, ?_⟩
  · intro z hz
    have f := hz.2.2.2
    exact le_antisymm (subLe (solvesGood hz) f.le g e.ge)
      (subLe g e.le (solvesGood hz) f.ge)
  · intro x hx
    exact (center l.hp ha hx).trans (subLe (baseGood l.hp ha) (sub l ha) g e.ge x)
  · intro n x
    exact ⟨iterBelow g e.ge n x, subEstimate g e.le mp hb mp k n x⟩

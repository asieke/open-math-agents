import OMAStatements.S_mo_440673

/-!
Translate the denominator into a monomial. The squared translated
coordinate is the variable in the upper incomplete gamma integral.
For the Hermite calculation, group each degree in the Cauchy product
of an even exponential and an ordinary exponential. Integrating the
linear exponential termwise produces a geometric series instead.
-/
open MeasureTheory Set Filter OMA.S_mo_440673
open scoped Topology

namespace GaussianPole
noncomputable section

private lemma exp_sum (w : ℝ) :
    HasSum (fun n : ℕ => w^n / n.factorial) (Real.exp w) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial w).hasSum

private def kernel (z t : ℝ) := Real.exp (-t) * Real.exp (z*Real.sqrt t) / t

private lemma psi_sum {q : ℝ} (hq : 0 < q) (z : ℝ) :
    HasSum (fun n : ℕ => upperHalf n q * z^n / n.factorial)
      (∫ t in Ioi q, kernel z t) := by
  let F (w : ℝ) (n : ℕ) (t : ℝ) :=
    Real.exp (-t) * ((w*Real.sqrt t)^n / n.factorial) / t
  have hs (w t : ℝ) : HasSum (fun n => F w n t) (kernel w t) :=
    ((exp_sum _).mul_left _).div_const _
  have hb : IntegrableOn (kernel |z|) (Ioi q) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) q).const_mul
      (Real.exp (|z|^2 / 2) / q)).mono' (by unfold kernel; apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := q))] with t ht
    have ht' : 0 < t := hq.trans ht
    unfold kernel
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add,
      div_mul_eq_mul_div, ← Real.exp_add]
    apply div_le_div₀ (Real.exp_pos _).le ?_ hq ht.le
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg (|z| - Real.sqrt t), Real.sq_sqrt ht'.le]
  have hm : Integrable (fun t => ∑' n, F |z| n t) (volume.restrict (Ioi q)) := by
    simp_rw [(hs |z| _).tsum_eq]
    exact hb
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi q))
    (F := F z) (f := kernel z) (F |z|) (fun _ => by unfold F; apply Measurable.aestronglyMeasurable; fun_prop)
    (fun n => by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := q))] with t ht
      have ht' := hq.trans ht
      simp [F, Real.norm_eq_abs, abs_of_pos ht',
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)])
    (ae_of_all _ fun t => (hs |z| t).summable) hm (ae_of_all _ fun t => hs z t)
  apply hsum.congr_fun
  intro n
  rw [upperHalf, ← integral_mul_const, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  unfold F
  rw [mul_pow]
  ring

private lemma psi_abs (q z : ℝ) (hq : 0 < q) :
    Summable fun n : ℕ => |upperHalf n q * z^n / n.factorial| := by
  exact (psi_sum hq z).summable.abs

private lemma gaussian_int {a b c : ℝ} (h : 0 < a/b) (hc : 0 < c) (d : ℝ) :
    IntegrableOn (fun x => Real.exp (-c*x^2+d*x) / (a+b*x)) (Ioi 0) := by
  have hb : b ≠ 0 := by intro he; simp [he] at h
  apply ((integrable_exp_neg_mul_sq (show 0 < c / 2 by positivity)).integrableOn.const_mul
    (Real.exp (d^2 / (2*c)) / (|b| * (a/b)))).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  have hn : |b| * (a/b) ≤ |a+b*x| := by
    rw [show a+b*x = b*(a/b+x) by field_simp, abs_mul, abs_of_pos (add_pos h hx')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (by positivity) hn
  rw [Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (d-c*x)]

private lemma closed (a b c d : ℝ) (h : 0 < a/b) (hc : 0 < c) :
    IntegrableOn (fun x => Real.exp (-c*x^2+d*x) / (a+b*x)) (Ioi 0) ∧
    integralValue a b c d = Real.exp (-c*(a/b)^2 - d*(a/b)) / (2*b) *
      psi (c*(a/b)^2) ((2*c*(a/b)+d)/Real.sqrt c) := by
  refine ⟨gaussian_int h hc _, ?_⟩
  let u := a/b
  let f := fun x : ℝ => c*(x+u)^2
  have hu : 0 < u := h
  have hb : b ≠ 0 := by intro he; simp [he] at h
  have hi : f '' Ioi 0 = Ioi (c*u^2) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change c*u^2 < c*(x+u)^2
      have : 0 < x := hx
      exact mul_lt_mul_of_pos_left (by nlinarith) hc
    · intro ht
      have ht' : u^2 < t/c := (lt_div_iff₀ hc).mpr (by rw [mul_comm]; exact ht)
      have hpos : 0 < t/c := lt_trans (by positivity) ht'
      refine ⟨Real.sqrt (t/c)-u, ?_, ?_⟩
      · rw [mem_Ioi, sub_pos]
        nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (t/c)]
      · unfold f
        rw [sub_add_cancel, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hc.ne']
  have hd (x : ℝ) (_ : x ∈ Ioi 0) :
      HasDerivWithinAt f (c*(2*(x+u))) (Ioi 0) x := by
    have e := (((hasDerivAt_id' x).add_const u).pow 2).const_mul c
    simpa [f] using e.hasDerivWithinAt (s := Ioi 0)
  have hin : InjOn f (Ioi 0) := by
    intro x hx y hy he
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have e := mul_left_cancel₀ hc.ne' he
    nlinarith
  have hq : 0 < c*u^2 := by positivity
  let z := (2*c*u+d)/Real.sqrt c
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hin (kernel z)
  rw [hi] at he
  change integralValue a b c d = Real.exp (-c*u^2-d*u)/(2*b) * psi (c*u^2) z
  rw [psi, (psi_sum hq z).tsum_eq, he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have hxu := add_pos hx' hu
  have hsq : Real.sqrt (f x) = Real.sqrt c * (x+u) := by
    rw [show f x = c*(x+u)^2 by rfl, Real.sqrt_mul hc.le, Real.sqrt_sq hxu.le]
  have hz : z * Real.sqrt (f x) = (2*c*u+d)*(x+u) := by
    rw [hsq]
    unfold z
    have := Real.sqrt_pos.mpr hc
    field_simp
  have ha : a+b*x = b*(x+u) := by unfold u; field_simp; ring
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by positivity), kernel, hz, ← Real.exp_add,
    show -c*x^2+d*x = (-c*u^2-d*u)+(-f x+(2*c*u+d)*(x+u)) by unfold f; ring,
    Real.exp_add, ha]
  unfold f
  field_simp

private lemma affine (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (w : ℝ) :
    (∫ x in Ioi w, g x) = ∫ x in Ioi (0:ℝ), r * g (r*x+w) := by
  have hi : (fun x => r*x+w) '' Ioi 0 = Ioi w := by
    rw [← Set.image_image (fun x => x+w) (fun x => r*x), image_mul_left_Ioi hr,
      image_add_const_Ioi, mul_zero, zero_add]
  have hd (x : ℝ) (_ : x ∈ Ioi 0) :
      HasDerivWithinAt (fun x => r*x+w) r (Ioi 0) x := by
    simpa using (((hasDerivAt_id' x).const_mul r).add_const w).hasDerivWithinAt (s := Ioi 0)
  have hn : InjOn (fun x => r*x+w) (Ioi 0) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr.ne' (add_right_cancel h)
  simpa only [hi, abs_of_pos hr, smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hn g

private lemma constant_case (a c d : ℝ) (hc : 0 < c) :
    integralValue a 0 c d =
      Real.sqrt Real.pi / (2*a*Real.sqrt c) * Real.exp (d^2/(4*c)) *
        erfc (-d/(2*Real.sqrt c)) := by
  have hr := Real.sqrt_pos.mpr hc
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  unfold erfc
  rw [affine _ hr, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  have e : -c*x^2+d*x = d^2/(4*c)+ -(Real.sqrt c*x+-d/(2*Real.sqrt c))^2 := by
    field_simp
    rw [Real.sq_sqrt hc.le]
    ring
  rw [e, Real.exp_add, zero_mul, add_zero]
  by_cases ha : a = 0
  · simp [ha]
  field_simp

private lemma exponential_case (a b d : ℝ) (h : 0 < a/b) (hd : d < 0) :
    integralValue a b 0 d = Real.exp (-d*(a/b)) / b * upperHalf 0 (-d*(a/b)) := by
  have hb : b ≠ 0 := by intro he; simp [he] at h
  rw [upperHalf, affine _ (neg_pos.mpr hd), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [pow_zero, mul_one, neg_zero, zero_mul, zero_add]
  rw [show d*x = -d*(a/b) + -(-d*x+-d*(a/b)) by ring, Real.exp_add]
  have : d ≠ 0 := hd.ne
  rw [show -d*x+-d*(a/b) = (-d/b)*(a+b*x) by field_simp; ring]
  rw [div_mul_eq_div_div]
  field_simp

private lemma elementary_case (a d : ℝ) (hd : d < 0) :
    integralValue a 0 0 d = -1/(a*d) := by
  simp only [integralValue, neg_zero, zero_mul, zero_add, add_zero]
  rw [integral_div, integral_exp_mul_Ioi hd, mul_zero, Real.exp_zero]
  ring


private lemma cauchy {g : ℕ → ℝ} {s : ℝ} (hg : HasSum g s) (w : ℝ) :
    HasSum (fun n => ∑ k ∈ Finset.range (n/2+1), w^k/k.factorial * g (n-2*k))
      (Real.exp w * s) := by
  let f (n : ℕ) := if n % 2 = 0 then w^(n/2) / (n/2).factorial else 0
  have he : HasSum (fun k => f (2*k)) (Real.exp w) := by
    exact (exp_sum w).congr_fun (fun k => by simp [f])
  have ho : HasSum (fun k => f (2*k+1)) 0 := by
    simp [f, hasSum_zero]
  have hf : HasSum f (Real.exp w) := by simpa using HasSum.even_add_odd (f := f) he ho
  have hm : Summable fun x : ℕ × ℕ => f x.1 * g x.2 :=
    summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have ht := (summable_sum_mul_range_of_summable_mul hm).hasSum
  rw [← hf.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hm,
    hf.tsum_eq, hg.tsum_eq] at ht
  apply ht.congr_fun
  intro n
  simp only [f, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ => 2*k) (fun i _ => i/2) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intros; omega
  · simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intros; simp

private def coeff (b c y : ℝ) (n k : ℕ) :=
  (-c)^k / k.factorial * ((-b*y)^(n-2*k) / (n-2*k).factorial)

private lemma hermite_eq (b : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) (n : ℕ) :
    (Real.sqrt c)^n / n.factorial * hermite n (-b*y/(2*Real.sqrt c)) =
      ∑ k ∈ Finset.range (n/2+1), coeff b c y n k := by
  have hs := Real.sqrt_pos.mpr hc
  have hn : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr n.factorial_pos
  rw [hermite, ← mul_assoc, div_mul_cancel₀ _ hn.ne', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have he : (Real.sqrt c)^n = c^k * (Real.sqrt c)^(n-2*k) := by
    conv_rhs => lhs; rw [← Real.sq_sqrt hc.le, ← pow_mul]
    rw [← pow_add, show 2*k+(n-2*k) = n by omega]
  unfold coeff
  rw [he, show -c = (-1)*c by ring, mul_pow (-1:ℝ),
    show 2*(-b*y/(2*Real.sqrt c)) = -b*y/Real.sqrt c by ring, div_pow]
  field_simp

private lemma generation (b : ℝ) {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    HasSum (fun n : ℕ => (Real.sqrt c * x)^n / n.factorial *
      hermite n (-b*y/(2*Real.sqrt c))) (Real.exp (-c*x^2-b*x*y)) := by
  rw [show -c*x^2-b*x*y = -c*x^2+(-b*y)*x by ring, Real.exp_add]
  apply (cauchy (exp_sum _) _).congr_fun
  intro n
  rw [mul_pow, mul_comm ((Real.sqrt c)^n), mul_div_assoc, mul_assoc,
    hermite_eq _ hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have he : x^n = (x^2)^k * x^(n-2*k) := by
    rw [← pow_mul, ← pow_add, show 2*k+(n-2*k) = n by omega]
  unfold coeff
  rw [he, mul_pow (-c), mul_pow (-b*y)]
  ring

private lemma moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ y in Ioi (0:ℝ), y^n * Real.exp (-(a*y))) =
      (1/a)^(n+1)*n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n:ℝ)+1 by positivity) ha
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_add (by positivity), Real.rpow_one,
    Real.rpow_natCast] at h
  simpa [Real.rpow_natCast, pow_succ] using h

private lemma moment_int {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun y => y^n * Real.exp (-(a*y))) (Ioi 0) := by
  by_contra h
  have he := moment ha n
  rw [integral_undef h] at he
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (show 0 < (1/a)^(n+1) * n.factorial by positivity).ne he

private def momentCoeff (a b c : ℝ) (n k : ℕ) :=
  (-c)^k / k.factorial * ((-b/a)^(n-2*k) / a)

private lemma coeff_factor (b c y : ℝ) (n k : ℕ) :
    coeff b c y n k * Real.exp (-(a*y)) =
      ((-c)^k / k.factorial * ((-b)^(n-2*k) / (n-2*k).factorial)) *
        (y^(n-2*k) * Real.exp (-(a*y))) := by
  unfold coeff
  rw [mul_pow]
  ring

private lemma int_coeff {a : ℝ} (ha : 0 < a) (b c : ℝ) (n k : ℕ) :
    (∫ y in Ioi (0:ℝ), coeff b c y n k * Real.exp (-(a*y))) =
      momentCoeff a b c n k := by
  simp_rw [coeff_factor]
  rw [integral_const_mul, moment ha, momentCoeff, pow_succ (1/a), div_pow, one_pow, div_pow]
  have hf : 0 < ((n-2*k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

private lemma term_formula {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b d : ℝ) (n : ℕ) :
    term a b c d n =
      (n.factorial:ℝ) / (-d)^(n+1) *
        ∑ k ∈ Finset.range (n/2+1), momentCoeff a b c n k := by
  have hm (k : ℕ) : IntegrableOn (fun y => coeff b c y n k * Real.exp (-(a*y))) (Ioi 0) := by
    simp_rw [coeff_factor]
    exact (moment_int ha _).const_mul _
  have hj (y : ℝ) :
      (Real.sqrt c)^n / n.factorial * (hermite n (-b*y/(2*Real.sqrt c)) *
      Real.exp (-(a*y))) =
      ∑ k ∈ Finset.range (n/2+1), coeff b c y n k * Real.exp (-(a*y)) := by
    rw [← mul_assoc, hermite_eq _ hc, Finset.sum_mul]
  rw [term, show (Real.sqrt c)^n / (-d)^(n+1) =
    (n.factorial:ℝ) / (-d)^(n+1) * ((Real.sqrt c)^n / n.factorial) by
      have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr n.factorial_pos
      field_simp, mul_assoc, ← integral_const_mul]
  simp_rw [hj]
  rw [integral_finsetSum _ (fun k _ => hm k)]
  simp_rw [int_coeff ha]

/-- Scaling out the factorial leaves coefficients of exp(-c x²)/(a+b x). -/
private lemma scaled {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : d < 0)
    (b x : ℝ) (n : ℕ) :
    term a b c d n * ((-d)*x)^n / n.factorial =
      1/(a*(-d)) * ∑ k ∈ Finset.range (n/2+1),
        (-c*x^2)^k / k.factorial * (-(b*x/a))^(n-2*k) := by
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hn : 0 < -d := by linarith
  rw [term_formula ha hc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have he : x^n = (x^2)^k * x^(n-2*k) := by
    rw [← pow_mul, ← pow_add, show 2*k+(n-2*k) = n by omega]
  unfold momentCoeff
  rw [mul_pow (-d), pow_succ (-d), he, mul_pow (-c), show -(b*x/a) = -b/a*x by ring,
    mul_pow (-b/a)]
  field_simp

private lemma asymptotic {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : d < 0) :
    Tendsto (fun n => term a b c d n * (a*(-d)) * (a*d/b)^n / n.factorial)
      atTop (𝓝 (Real.exp (-c*(a/b)^2))) := by
  have ht : Tendsto (fun n : ℕ => n/2 + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  apply ((exp_sum _).tendsto_sum_nat.comp ht).congr'
  filter_upwards with n
  have he := scaled ha hc hd b (-(a/b)) n
  rw [show -d * -(a/b) = a*d/b by ring,
    show -(b * -(a/b) / a) = 1 by field_simp, neg_sq] at he
  simp only [one_pow, mul_one] at he
  rw [show term a b c d n * (a * -d) * (a*d/b)^n / n.factorial =
    (a*(-d)) * (term a b c d n * (a*d/b)^n / n.factorial) by ring, he, ← mul_assoc,
    mul_one_div, div_self (mul_pos ha (neg_pos.mpr hd)).ne', one_mul]
  rfl

private lemma diverges {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : d < 0) : ¬ Summable (term a b c d) := by
  intro hs
  have ht := (hs.tendsto_atTop_zero.mul_const (a*(-d))).mul
    (FloorSemiring.tendsto_pow_div_factorial_atTop (a*d/b))
  simp only [zero_mul, ← mul_div_assoc] at ht
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique (asymptotic ha hb hc hd) ht)

private lemma wrong_scale (a b c d : ℝ) (hc : 0 < c) :
    printed a b c d = term a (b * Real.sqrt c) c d := by
  have hs := Real.sqrt_pos.mpr hc
  ext n
  simp only [printed, term, show ∀ y : ℝ, -(b*Real.sqrt c)*y/(2*Real.sqrt c) = -b*y/2
    from fun _ => by field_simp]

private lemma borel_sum {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : d < 0)
    (b x : ℝ) (hx : |b*x/a| < 1) :
    HasSum (fun n => term a b c d n * ((-d)*x)^n / n.factorial)
      (borel a b c d x) := by
  simp_rw [scaled ha hc hd b x]
  have hg := hasSum_geometric_of_abs_lt_one (show |-(b*x/a)| < 1 by rwa [abs_neg])
  have he : borel a b c d x = 1/(a*(-d)) * (Real.exp (-c*x^2) * (1 - -(b*x/a))⁻¹) := by
    rw [OMA.S_mo_440673.borel, show 1 - -(b*x/a) = (a+b*x)/a by field_simp; ring, inv_div]
    have hn : a+b*x ≠ 0 := by
      have hl := (abs_lt.mp hx).1
      rw [lt_div_iff₀ ha] at hl
      linarith
    field_simp
  rw [he]
  exact (cauchy hg _).mul_left _

private lemma laplace (a b c d : ℝ) (hd : d < 0) :
    (∫ x in Ioi (0:ℝ), (-d) * Real.exp (d*x) * borel a b c d x) =
      integralValue a b c d := by
  have hn : d ≠ 0 := hd.ne
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [OMA.S_mo_440673.borel, Real.exp_add]
  field_simp

end
end GaussianPole

open GaussianPole

theorem OMA.solution : type_of% @OMA.S_mo_440673.main := by
  refine ⟨psi_abs, closed, constant_case, exponential_case, elementary_case, ?_⟩
  intro a b c d ha hb hc hd
  have hw := wrong_scale a b c d hc
  refine ⟨generation b hc, asymptotic ha hb hc hd, diverges ha hb hc hd, hw, ?_,
    borel_sum ha hc hd b, ?_, laplace _ _ _ _ hd⟩
  · rw [hw]
    exact diverges ha (mul_pos hb (Real.sqrt_pos.mpr hc)) hc hd
  · intro x hx
    have h : a+b*x ≠ 0 := (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hx)).ne'
    unfold OMA.S_mo_440673.borel
    fun_prop (disch := assumption)

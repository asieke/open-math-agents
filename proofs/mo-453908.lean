import OMAStatements.S_mo_453908

namespace MO453908Aux

open Complex Finset

lemma gamma_shift (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    Gamma (s + m + 1) = Gamma s * ∏ j ∈ range (m+1), (s + j) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, range_one, prod_singleton]
    rw [Gamma_add_one s (by intro h; simp [h] at hs)]; ring
  | succ m ih =>
    have hne : s + ((m:ℕ):ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]
    rw [prod_range_succ, show s + ((m+1 : ℕ) : ℂ) + 1 = (s + m + 1) + 1 by push_cast; ring,
      Gamma_add_one _ hne, ih]
    push_cast; ring

lemma beta_nat (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    ∫ x : ℝ in 0..1, (x : ℂ) ^ (s-1) * (1-(x : ℂ)) ^ m
      = (m.factorial : ℂ) / ∏ j ∈ range (m+1), (s + j) := by
  have h := Gamma_mul_Gamma_eq_betaIntegral hs (t := (m:ℂ) + 1) (by simp; linarith [m.cast_nonneg (α := ℝ)])
  have hB : betaIntegral s ((m:ℂ)+1) = ∫ x : ℝ in 0..1, (x : ℂ) ^ (s-1) * (1-(x : ℂ)) ^ m := by
    unfold betaIntegral
    congr 1; ext x; congr 1; rw [add_sub_cancel_right, cpow_natCast]
  rw [← hB, Gamma_nat_eq_factorial, ← add_assoc, gamma_shift s hs m] at *
  have hG := Gamma_ne_zero_of_re_pos hs
  have hP : ∏ j ∈ range (m+1), (s + (j:ℂ)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j _ h
    have := congrArg Complex.re h; simp at this; linarith [j.cast_nonneg (α := ℝ)]
  rw [eq_div_iff hP]; apply mul_left_cancel₀ hG; linear_combination -h

lemma cpow_int (s : ℂ) (hs : 0 < s.re) (g : ℝ → ℂ) (hg : Continuous g) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s-1) * g x) MeasureTheory.volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s-1)) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  exact h1.mul_continuousOn hg.continuousOn

lemma part1 (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k : ℕ) :
    OMA.S_mo_453908.transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j *
      OMA.S_mo_453908.scaledLower (s+j) a := by
  unfold OMA.S_mo_453908.transform OMA.S_mo_453908.scaledLower
  have hint : ∀ j : ℕ, IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (s + j - 1) * cexp (I * a * x)) MeasureTheory.volume 0 1 := by
    intro j
    exact cpow_int (s + j) (by simp; linarith [j.cast_nonneg (α := ℝ)]) _ (by fun_prop)
  calc _ = ∫ x : ℝ in 0..1, ∑ j ∈ range (k+1),
        ((-1 : ℂ)^j * k.choose j) * ((x : ℂ) ^ (s + j - 1) * cexp (I * a * x)) := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
        have hb : (1 - (x:ℂ))^k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * (x:ℂ)^j := by
          rw [show 1 - (x:ℂ) = -x + 1 by ring, add_pow]
          refine sum_congr rfl fun j _ => ?_
          rw [neg_pow]; simp; ring
        rw [hb, mul_sum, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [show s + (j:ℂ) - 1 = (s - 1) + j by ring, cpow_add _ _ hx0, cpow_natCast]
        ring
    _ = ∑ j ∈ range (k+1), ∫ x : ℝ in 0..1,
        ((-1 : ℂ)^j * k.choose j) * ((x : ℂ) ^ (s + j - 1) * cexp (I * a * x)) :=
        intervalIntegral.integral_finsetSum (fun j _ => (hint j).const_mul _)
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
lemma norm_mono (s : ℂ) (hs : 0 < s.re) (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    ‖s + y‖ ≤ ‖s + x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp
  nlinarith

lemma part2 (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k : ℕ) (ha : |a| < ‖s + (k : ℂ) + 1‖) :
    ‖OMA.S_mo_453908.transform s a k‖ ≤ (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) /
      (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1) := by
  set R := ‖s + (k : ℂ) + 1‖ with hR
  set P := ∏ j ∈ range (k+1), ‖s + (j : ℂ)‖ with hP
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg a) ha
  have hsj : ∀ j : ℕ, 0 < ‖s + (j:ℂ)‖ := by
    intro j; apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h; simp at this; linarith [j.cast_nonneg (α := ℝ)]
  have hP0 : 0 < P := prod_pos (fun j _ => hsj j)
  set r := |a| / R with hr
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg a) hR0.le
  have hr1 : r < 1 := (div_lt_one hR0).mpr ha
  let F : ℕ → ℝ → ℂ := fun n t => cexp (I * a) * ((-I * a) ^ n / n.factorial *
      ((t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ (k+n)))
  have hFint : ∀ n, IntervalIntegrable (F n) MeasureTheory.volume 0 1 := by
    intro n
    have h1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s-1)) MeasureTheory.volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    have h2 := h1.mul_continuousOn (g := fun t : ℝ => (1 - (t:ℂ)) ^ (k+n))
      (by fun_prop : Continuous fun t : ℝ => (1 - (t:ℂ)) ^ (k+n)).continuousOn
    exact (h2.const_mul _).const_mul _
  have hsum : HasSum (fun n => ∫ t in (0:ℝ)..1, F n t) (OMA.S_mo_453908.transform s a k) := by
    unfold OMA.S_mo_453908.transform
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => |a| ^ n / n.factorial * t ^ (s.re - 1)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (intervalIntegrable_iff.mp (hFint n)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht1 : ‖(1 - (t:ℂ)) ^ (k+n)‖ ≤ 1 := by
        rw [norm_pow]
        apply pow_le_one₀ (norm_nonneg _)
        rw [show (1 - (t:ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have he : ‖cexp (I * a)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I a
      simp only [F, norm_mul, norm_div, norm_pow, he, norm_neg, norm_I, Complex.norm_real,
        Real.norm_eq_abs, RCLike.norm_natCast, norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
      have hpos : 0 ≤ |a| ^ n / (n.factorial : ℝ) := by positivity
      have hpos2 : 0 ≤ t ^ (s.re - 1) := Real.rpow_nonneg ht.1.le _
      show _ ≤ |a| ^ n / (n.factorial : ℝ) * t ^ (s.re - 1)
      calc _ = |a| ^ n / (n.factorial : ℝ) * t ^ (s.re - 1) * ‖(1 - (t:ℂ))‖ ^ (k+n) := by ring
        _ ≤ |a| ^ n / (n.factorial : ℝ) * t ^ (s.re - 1) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hpos hpos2)
            rw [← norm_pow]; exact ht1
        _ = _ := by ring
    · exact Filter.Eventually.of_forall (fun t _ =>
        (Real.summable_pow_div_factorial |a|).mul_right _)
    · have : (fun t : ℝ => ∑' n : ℕ, |a| ^ n / n.factorial * t ^ (s.re - 1)) =
          fun t => (∑' n : ℕ, |a| ^ n / n.factorial) * t ^ (s.re - 1) := by
        funext t; rw [tsum_mul_right]
      rw [this]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · refine Filter.Eventually.of_forall (fun t _ => ?_)
      have h := (NormedSpace.expSeries_div_hasSum_exp (-I * a * (1 - (t:ℂ)))).mul_left
        (cexp (I * a) * ((t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k))
      rw [← Complex.exp_eq_exp_ℂ] at h
      have e1 : (fun n => F n t) = fun i => cexp (I * a) * ((t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k) *
          ((-I * a * (1 - (t:ℂ))) ^ i / (i.factorial : ℂ)) := by
        funext n; simp only [F]
        rw [show (-I * a * (1 - (t:ℂ))) ^ n = (-I * a) ^ n * (1 - (t:ℂ)) ^ n from mul_pow _ _ _, pow_add]; ring
      have e2 : cexp (I * a) * ((t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k) * cexp (-I * a * (1 - (t:ℂ)))
          = (t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k * cexp (I * a * t) := by
        rw [show cexp (I * a) * ((t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k) * cexp (-I * a * (1 - (t:ℂ)))
          = (t : ℂ) ^ (s-1) * (1 - (t:ℂ)) ^ k * (cexp (I * a) * cexp (-I * a * (1 - (t:ℂ)))) by ring,
          ← Complex.exp_add]
        congr 2; ring
      rw [e2] at h
      rw [e1]
      exact h
  have hval : ∀ n, ∫ t in (0:ℝ)..1, F n t = cexp (I * a) * ((-I * a) ^ n / n.factorial *
      (((k+n).factorial : ℂ) / ∏ j ∈ range (k+n+1), (s + j))) := by
    intro n
    simp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, beta_nat s hs]
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k
    (r := r) (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).mul_left
    ((k.factorial : ℝ) / P)
  have := hsum.norm_le_of_bounded hgeom ?_
  · convert this using 1
    field_simp
  intro n
  rw [hval n]
  have he : ‖cexp (I * a)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I a
  simp only [norm_mul, norm_div, norm_pow, he, norm_neg, norm_I, Complex.norm_real,
    Real.norm_eq_abs, RCLike.norm_natCast, norm_prod, one_mul]
  have hQ : P * R ^ n ≤ ∏ j ∈ range (k+n+1), ‖s + (j:ℂ)‖ := by
    rw [show k + n + 1 = (k+1) + n by ring, prod_range_add]
    apply mul_le_mul_of_nonneg_left _ hP0.le
    rw [show R ^ n = ∏ _i ∈ range n, R by simp]
    apply prod_le_prod (fun _ _ => hR0.le)
    intro i _
    rw [hR]
    have := norm_mono s hs ((k+1+i : ℕ) : ℝ) ((k : ℝ) + 1) (by positivity) (by push_cast; linarith [i.cast_nonneg (α := ℝ)])
    push_cast at this ⊢
    simpa [add_assoc] using this
  have hfac : ((k+n).factorial : ℝ) = (n+k).choose k * n.factorial * k.factorial := by
    rw [add_comm k n]; exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  rw [hfac, hr, div_pow]
  have hn0 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hQ0 : 0 < P * R ^ n := by positivity
  calc |a| ^ n / (n.factorial : ℝ) * ((((n + k).choose k : ℕ) : ℝ) * n.factorial * k.factorial /
        ∏ b ∈ range (k + n + 1), ‖s + (b:ℂ)‖)
      = (|a| ^ n * ((n + k).choose k : ℕ) * k.factorial) / ∏ b ∈ range (k + n + 1), ‖s + (b:ℂ)‖ := by
        field_simp
    _ ≤ (|a| ^ n * ((n + k).choose k : ℕ) * k.factorial) / (P * R ^ n) :=
        div_le_div_of_nonneg_left (by positivity) hQ0 hQ
    _ = _ := by field_simp

end MO453908Aux

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  exact ⟨MO453908Aux.part1 s hs a k, fun ha => MO453908Aux.part2 s hs a k ha⟩

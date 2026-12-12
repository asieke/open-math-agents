import OMAStatements.S_mo_417846

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_417846

section

/-!
# Occupation bounds from assignment potentials

Source: https://mathoverflow.net/questions/417846

For the classical Aleksandrov–Krylov estimates on occupation times,
see N. V. Krylov, https://arxiv.org/abs/1809.07184 and
https://arxiv.org/abs/2001.03660. Here is a direct argument using the
weak generator identity. A finite assignment problem builds a potential
with corners at all the centers in a packing. After smoothing, a radial
integration by parts detects each corner in an average of the Laplacian.
This replaces a Monge–Ampère construction. For the large-time assertion
we use a separate late-block argument with Gaussian increments.
-/

noncomputable abbrev cd {d : ℕ} := @coordinateDerivative d

noncomputable def axis {d : ℕ} (i : Fin d) : Point d := Pi.single i 1

noncomputable def lap {d : ℕ} (f : Point d → ℝ) (x : Point d) :=
  ∑ i, cd (cd f i) i x

variable {d : ℕ} {f g : Point d → ℝ}

lemma cd_line (hf : Differentiable ℝ f) (i : Fin d) (x : Point d) :
    HasDerivAt (fun t : ℝ => f (x + t • axis i)) (fderiv ℝ f x (axis i)) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x)
  have he := ((hf _).hasFDerivAt.comp_hasDerivAt _ hd)
  simpa [Function.comp_def] using he

lemma cd_eq (hf : Differentiable ℝ f) (i : Fin d) (x : Point d) :
    cd f i x = fderiv ℝ f x (axis i) := (cd_line hf i x).deriv

lemma cd_has (hf : Differentiable ℝ f) (i : Fin d) (x : Point d) :
    HasDerivAt (fun t : ℝ => f (x + t • axis i)) (cd f i x) 0 := by
  rw [cd_eq hf]
  exact cd_line hf i x

lemma cd_one (hf : ContDiff ℝ 2 f) (i : Fin d) : ContDiff ℝ 1 (cd f i) := by
  have he : cd f i = fun x => fderiv ℝ f x (axis i) :=
    funext (cd_eq (hf.differentiable (by decide)) i)
  rw [he]
  exact (hf.fderiv_right (by decide)).clm_apply contDiff_const

lemma cd_cont (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (cd f i) := by
  have he : cd f i = fun x => fderiv ℝ f x (axis i) :=
    funext (cd_eq (hf.differentiable (by decide)) i)
  rw [he]
  exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const

lemma lap_cont (hf : ContDiff ℝ 2 f) : Continuous (lap f) :=
  continuous_finsetSum _ fun i _ => cd_cont (cd_one hf i) i

lemma cd_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    cd (fun y => f y * g y) i = fun x => cd f i x * g x + f x * cd g i x := by
  ext x
  have he := ((cd_has hf i x).mul (cd_has hg i x)).deriv
  simpa [cd, coordinateDerivative, axis, Pi.mul_def] using he

lemma cd_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    cd (fun y => f y + g y) i = fun x => cd f i x + cd g i x := by
  ext x
  exact ((cd_has hf i x).add (cd_has hg i x)).deriv

lemma cd_minus (hf : Differentiable ℝ f) (i : Fin d) (c : ℝ) :
    cd (fun y => f y - c) i = cd f i := by
  ext x
  exact ((cd_has hf i x).sub_const c).deriv

lemma cd_twice (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i j : Fin d) :
    cd (cd (fun y => f y * g y) i) j = fun x =>
      cd (cd f i) j x * g x + cd f i x * cd g j x +
      (cd f j x * cd g i x + f x * cd (cd g i) j x) := by
  have hf' := hf.differentiable (by decide)
  have hg' := hg.differentiable (by decide)
  have h₁ := (cd_one hf i).differentiable (by decide)
  have h₂ := (cd_one hg i).differentiable (by decide)
  rw [cd_mul hf' hg', cd_add (h₁.fun_mul hg') (hf'.fun_mul h₂), cd_mul h₁ hg', cd_mul hf' h₂]

end

section

noncomputable def cap (x : ℝ) := max x 0

lemma cap_pow_deriv (x : ℝ) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun t => cap t ^ (n+1)) (((n+1:ℕ):ℝ)*cap x^n) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [cap, max_eq_right h.le, zero_pow hn.ne', mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [cap, max_eq_right ht.le]
  · subst x
    have h₁ : HasDerivWithinAt (fun t => cap t^(n+1)) (((n+1:ℕ):ℝ)*cap 0^n)
        (Iic (0:ℝ)) 0 := by
      rw [cap, max_self, zero_pow hn.ne', mul_zero]
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht
        simp [cap, max_eq_right (mem_Iic.mp ht)]
      simp [cap]
    have h₂ : HasDerivWithinAt (fun t => cap t^(n+1)) (((n+1:ℕ):ℝ)*cap 0^n)
        (Ici (0:ℝ)) 0 := by
      have hd : HasDerivAt (fun t : ℝ => t^(n+1)) (((n+1:ℕ):ℝ)*cap 0^n) 0 := by
        simpa [cap] using (hasDerivAt_id' (0:ℝ)).fun_pow (n+1)
      apply hd.hasDerivWithinAt.congr
      · intro t ht
        simp [cap, max_eq_left (mem_Ici.mp ht)]
      simp [cap]
    exact (h₁.union h₂).hasDerivAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => t^(n+1)) (((n+1:ℕ):ℝ)*cap x^n) x := by
    simpa [cap,max_eq_left h.le] using (hasDerivAt_id' x).fun_pow (n+1)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht
  simp [cap,max_eq_left ht.le]

lemma cap_sq_deriv (x : ℝ) : HasDerivAt (fun t => cap t^2) (2*cap x) x := by
  simpa using cap_pow_deriv x 1 one_pos

lemma cap_cube_deriv (x : ℝ) : HasDerivAt (fun t => cap t^3) (3*cap x^2) x := by
  simpa using cap_pow_deriv x 2 (by decide)

lemma cap_cube_smooth : ContDiff ℝ 2 (fun t => cap t^3) := by
  have hd : deriv (fun t => cap t^3) = fun x => 3*cap x^2 :=
    funext fun x => (cap_cube_deriv x).deriv
  have h₂ : deriv (fun t => cap t^2) = fun x => 2*cap x :=
    funext fun x => (cap_sq_deriv x).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x => (cap_cube_deriv x).differentiableAt, by simp, ?_⟩
  rw [hd]
  apply contDiff_const.mul
  refine (contDiff_succ_iff_deriv (n := 0)).mpr
    ⟨fun x => (cap_sq_deriv x).differentiableAt, by simp, ?_⟩
  rw [h₂, contDiff_zero]
  unfold cap
  fun_prop

end

section

variable {d : ℕ}

noncomputable def sn (x : Point d) := ∑ i, x i ^ 2

lemma sn_nonneg (x : Point d) : 0 ≤ sn x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sn_coordinate (x : Point d) (i : Fin d) : x i ^ 2 ≤ sn x :=
  Finset.single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma coordinate_abs (x : Point d) (i : Fin d) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

lemma norm_bound (x : Point d) : ‖x‖ ≤ euclideanNorm x := by
  apply (pi_norm_le_iff_of_nonneg (by unfold euclideanNorm; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_sqrt (sn_coordinate x i)

lemma norm_sq_bound (x : Point d) : ‖x‖^2 ≤ sn x := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_bound x) 2
  exact h.trans_eq (Real.sq_sqrt (sn_nonneg _))

lemma euclidean_bound (x : Point d) : euclideanNorm x ≤ (d:ℝ) * ‖x‖ := by
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  calc
    _ ≤ ∑ _i : Fin d, ‖x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      gcongr
      exact coordinate_abs x i
    _ = (d:ℝ) * ‖x‖^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      have h : (d:ℝ) ≤ d^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma axis_value (i j : Fin d) : axis i j = if j = i then 1 else 0 := by
  simp [axis, Pi.single_apply]

lemma axis_abs (i j : Fin d) : |axis i j| ≤ 1 := by
  rw [axis_value]
  split <;> norm_num

lemma line_coordinate (x : Point d) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => (x + t • axis i) j) (axis i j) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (axis i j)).const_add (x j))

lemma sn_smooth : ContDiff ℝ 2 (sn (d := d)) := by
  unfold sn
  fun_prop

lemma line_sn (x : Point d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => sn (x+t • axis i)) (2*x i) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (line_coordinate x i j).fun_pow 2)
  simpa [sn,axis_value] using h

end

section

variable {d : ℕ}

noncomputable def radiusSq (x : Point d) := 1 + sn x

noncomputable def cutArg (e : ℝ) (x : Point d) := 1 - e * log (radiusSq x)

noncomputable def cut (e : ℝ) (x : Point d) := cap (cutArg e x)^3

noncomputable def frac (i : Fin d) (x : Point d) := x i / radiusSq x

lemma radiusSq_pos (x : Point d) : 0 < radiusSq x := add_pos_of_pos_of_nonneg one_pos (sn_nonneg _)

lemma frac_abs (x : Point d) (i : Fin d) : |frac i x| ≤ 1 := by
  rw [frac, abs_div, abs_of_pos (radiusSq_pos _), div_le_iff₀ (radiusSq_pos _), one_mul]
  unfold radiusSq
  nlinarith [sn_coordinate x i, sq_nonneg (|x i|-1), sq_abs (x i)]

lemma frac_norm (x : Point d) (i : Fin d) : ‖x‖ * |frac i x| ≤ 1 := by
  rw [frac, abs_div, abs_of_pos (radiusSq_pos _), ← mul_div_assoc,
    div_le_iff₀ (radiusSq_pos _), one_mul]
  unfold radiusSq
  nlinarith [norm_sq_bound x, coordinate_abs x i, norm_nonneg x]

lemma cut_smooth (e : ℝ) : ContDiff ℝ 2 (cut (d := d) e) := by
  have hl := (contDiff_const (c := (1:ℝ))).add (sn_smooth (d := d))
  have ha : ContDiff ℝ 2 (cutArg (d := d) e) :=
    contDiff_const.sub (contDiff_const.mul (hl.log fun x => (radiusSq_pos x).ne'))
  exact cap_cube_smooth.comp ha

lemma arg_line (e : ℝ) (x : Point d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => cutArg e (x+t • axis i)) (-2*e*frac i x) 0 := by
  have h : 1 + sn (x + (0:ℝ) • axis i) ≠ 0 := by simpa [radiusSq] using (radiusSq_pos x).ne'
  have hd := ((((line_sn x i).const_add 1).log h).const_mul e).const_sub 1
  convert hd using 1 <;> try rfl
  simp only [frac, radiusSq, zero_smul, add_zero]
  ring

lemma frac_line (x : Point d) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => frac i (x+t • axis j))
      (axis j i / radiusSq x - 2 * frac i x * frac j x) 0 := by
  have h : 1 + sn (x + (0:ℝ) • axis j) ≠ 0 := by simpa [radiusSq] using (radiusSq_pos x).ne'
  have hd := (line_coordinate x j i).fun_div ((line_sn x j).const_add 1) h
  convert hd using 1 <;> try rfl
  simp only [frac, radiusSq, zero_smul, add_zero]
  have hp : 0 < 1 + sn x := radiusSq_pos x
  field_simp

lemma cut_cd (e : ℝ) (i : Fin d) :
    cd (cut e) i = fun x => -6*e*cap (cutArg e x)^2*frac i x := by
  ext x
  have hd := ((cap_cube_deriv _).comp (0:ℝ) (arg_line e x i))
  convert hd.deriv using 1 <;> try rfl
  simp only [zero_smul, add_zero]
  ring

lemma cut_second (e : ℝ) (i j : Fin d) (x : Point d) :
    cd (cd (cut e) i) j x =
      24*e^2*cap (cutArg e x)*frac i x*frac j x -
        6*e*cap (cutArg e x)^2*(axis j i / radiusSq x - 2 * frac i x * frac j x) := by
  rw [cut_cd]
  have h₁ := (cap_sq_deriv _).comp (0:ℝ) (arg_line e x j)
  have hd := (h₁.const_mul (-6*e)).fun_mul (frac_line x i j)
  convert hd.deriv using 1 <;> try rfl
  simp only [Function.comp_apply, zero_smul, add_zero]
  ring

end

section

variable {d : ℕ} {e : ℝ}

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := le_max_right _ _

lemma cut_cap_le (he : 0 < e) (x : Point d) : cap (cutArg e x) ≤ 1 := by
  have h : 1 ≤ radiusSq x := le_add_of_nonneg_right (sn_nonneg x)
  exact max_le (sub_le_self _ (mul_nonneg he.le (log_nonneg h))) zero_le_one

lemma cut_nonneg (e : ℝ) (x : Point d) : 0 ≤ cut e x := pow_nonneg (cap_nonneg _) _

lemma cut_le (he : 0 < e) (x : Point d) : cut e x ≤ 1 :=
  pow_le_one₀ (cap_nonneg _) (cut_cap_le he x)

lemma cut_zero (e : ℝ) : cut e (0 : Point d) = 1 := by
  simp [cut,cutArg,radiusSq,sn,cap]

lemma cut_out (he : 0 < e) (x : Point d) (hx : exp (1/e) < ‖x‖) :
    cap (cutArg e x) = 0 := by
  have h : exp (1/e) < radiusSq x := by
    unfold radiusSq
    nlinarith [norm_sq_bound x]
  have h' := (lt_log_iff_exp_lt (radiusSq_pos _)).mpr h
  rw [div_lt_iff₀ he] at h'
  exact max_eq_right (by unfold cutArg; linarith)

lemma cut_compact (he : 0 < e) : HasCompactSupport (cut (d := d) e) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Point d) (exp (1/e)))
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [cut,cut_out he x hx]

lemma cut_first_bound (he : 0 < e) (x : Point d) (i : Fin d) :
    |cd (cut e) i x| ≤ 6*e*|frac i x| := by
  rw [cut_cd, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos he,
    abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (cap_nonneg _) (cut_cap_le he x)))
    (abs_nonneg _)

lemma cut_second_bound (he : 0 < e) (he' : e ≤ 1) (x : Point d) (i j : Fin d) :
    |cd (cd (cut e) i) j x| ≤ 42*e := by
  have ha := cut_cap_le he x
  have hn := cap_nonneg (cutArg e x)
  have hi := frac_abs x i
  have hj := frac_abs x j
  have hk : |axis j i / radiusSq x| ≤ 1 := by
    rw [abs_div, abs_of_pos (radiusSq_pos _), div_le_iff₀ (radiusSq_pos _), one_mul]
    exact (axis_abs _ _).trans (le_add_of_nonneg_right (sn_nonneg x))
  have hb : |axis j i / radiusSq x - 2 * frac i x * frac j x| ≤ 3 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    norm_num
    calc
      _ ≤ (1:ℝ) + 2*1*1 := by gcongr
      _ = _ := by norm_num
  rw [cut_second]
  apply (abs_sub _ _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg hn, abs_of_pos he]
  norm_num
  calc
    _ ≤ 24*e*1*1*1 + 6*e*1^2*3 := by
      have he₂ : e^2 ≤ e := by nlinarith
      gcongr
    _ = _ := by ring

end

section

structure Elliptic {d : ℕ} (L C D M : ℝ) (b : Point d → Point d)
    (σ : Point d → Fin d → Fin d → ℝ) : Prop where
  lp : 0 < L
  cp : 0 < C
  dp : 0 < D
  mp : 0 < M
  drift : ∀ x y, euclideanNorm (b x - b y) ≤ L * euclideanNorm (x - y)
  orig : euclideanNorm (b 0) < M
  bound : ∀ x i j, |σ x i j| < D
  meas : ∀ i j, Measurable (fun x => σ x i j)
  pos : ∀ (x ξ : Point d), C * (∑ i, (ξ i) ^ 2) ≤
    ∑ k, (∑ i, ξ i * σ x i k) ^ 2

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}

noncomputable def cov (σ : Point d → Fin d → Fin d → ℝ) (x : Point d) (i j : Fin d) :=
  ∑ k, σ x i k * σ x j k

lemma sum_abs_bound {R : ℝ} {f : Fin d → ℝ} (hf : ∀ i, |f i| ≤ R) :
    |∑ i, f i| ≤ d * R := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => R) (fun i _ => hf i)).trans
  simp

lemma Elliptic.cov_bound (h : Elliptic L C D M b σ) (x : Point d) (i j : Fin d) :
    |cov σ x i j| ≤ d*(D*D) := by
  apply sum_abs_bound
  intro k
  rw [abs_mul]
  exact mul_le_mul (h.bound _ _ _).le (h.bound _ _ _).le (abs_nonneg _) h.dp.le

lemma Elliptic.drift_cont (h : Elliptic L C D M b σ) : Continuous b := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨L*d,mul_nonneg h.lp.le (Nat.cast_nonneg _)⟩) _).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply (norm_bound _).trans
  apply (h.drift x y).trans
  change L * euclideanNorm (x-y) ≤ L*d*‖x-y‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (euclidean_bound _) h.lp.le

lemma Elliptic.drift_bound (h : Elliptic L C D M b σ) (x : Point d) (i : Fin d) :
    |b x i| ≤ M + L*d*‖x‖ := by
  have h₁ := h.drift x 0
  rw [sub_zero] at h₁
  apply (coordinate_abs (b x) i).trans
  have h₂ := (norm_bound _).trans (h₁.trans (mul_le_mul_of_nonneg_left (euclidean_bound _) h.lp.le))
  calc
    ‖b x‖ ≤ ‖b x - b 0‖ + ‖b 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith [norm_bound (b 0), h.orig]

noncomputable def scaleErr (d : ℕ) (L D M : ℝ) : ℝ :=
  d*(6*(M+L*d)) + d*(d*(d*(D*D)*42))/2

lemma Elliptic.cut_gen (h : Elliptic L C D M b σ) (he : 0 < e) (he' : e ≤ 1)
    (x : Point d) : |generator b σ (cut e) x| ≤ scaleErr d L D M * e := by
  have hL := h.lp
  have hM := h.mp
  have h₁ : ∀ i : Fin d, |b x i * cd (cut e) i x| ≤ 6*(M+L*d)*e := by
    intro i
    rw [abs_mul]
    apply (mul_le_mul (h.drift_bound x i) (cut_first_bound he x i) (abs_nonneg _) (by positivity)).trans
    have h₂ := mul_le_of_le_one_right hM.le (frac_abs x i)
    have h₃ := mul_le_of_le_one_right (show 0 ≤ L*d by positivity) (frac_norm x i)
    linarith [mul_le_mul_of_nonneg_right (add_le_add h₂ h₃) he.le]
  have h₂ : ∀ i j : Fin d, |cov σ x i j * cd (cd (cut e) i) j x| ≤ d*(D*D)*(42*e) := by
    intro i j
    rw [abs_mul]
    exact mul_le_mul (h.cov_bound x i j) (cut_second_bound he he' x i j)
      (abs_nonneg _) (by have := h.dp; positivity)
  unfold generator
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (add_le_add (sum_abs_bound h₁)
    (div_le_div_of_nonneg_right (sum_abs_bound (fun i => sum_abs_bound (h₂ i)))
      (show (0:ℝ) ≤ 2 by norm_num))).trans
  unfold scaleErr
  exact le_of_eq (by ring)

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {f g : Point d → ℝ}

lemma cd_compact (hf : Differentiable ℝ f) (hs : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (cd f i) := by
  rw [show cd f i = fun x => fderiv ℝ f x (axis i) from funext (cd_eq hf i)]
  exact (hs.fderiv ℝ).comp_left (g := fun a => a (axis i)) rfl

lemma Elliptic.cov_meas (h : Elliptic L C D M b σ) (i j : Fin d) :
    Measurable (fun x => cov σ x i j) := by
  unfold cov
  exact Finset.measurable_sum _ fun k _ => (h.meas i k).mul (h.meas j k)

lemma Elliptic.gen_meas (h : Elliptic L C D M b σ) (hf : ContDiff ℝ 2 f) :
    Measurable (generator b σ f) := by
  apply Measurable.add
  · exact Finset.measurable_sum _ fun i _ =>
      ((continuous_apply i).comp h.drift_cont).measurable.mul (cd_one hf i).continuous.measurable
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (h.cov_meas i j).mul (cd_cont (cd_one hf i) j).measurable

lemma Elliptic.gen_int (h : Elliptic L C D M b σ) (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable (generator b σ f) μ := by
  have hk := cd_compact (hf.differentiable (by decide)) hs
  apply Integrable.add
  · apply integrable_finsetSum
    intro i _
    exact (((continuous_apply i).comp h.drift_cont).mul (cd_one hf i).continuous).integrable_of_hasCompactSupport
      ((hk i).mul_left (f := fun x => b x i))
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have ht := cd_compact ((cd_one hf i).differentiable (by decide)) (hk i) j
  exact ((cd_cont (cd_one hf i) j).integrable_of_hasCompactSupport ht).bdd_mul
    (h.cov_meas i j).aestronglyMeasurable (Eventually.of_forall fun x => h.cov_bound x i j)

noncomputable def cross (σ : Point d → Fin d → Fin d → ℝ) (f g : Point d → ℝ)
    (x : Point d) := (∑ i, ∑ j, cov σ x i j *
      (cd f i x * cd g j x + cd f j x * cd g i x)) / 2

lemma prod_gen (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (b : Point d → Point d)
    (σ : Point d → Fin d → Fin d → ℝ) (x : Point d) :
    generator b σ (fun y => f y * g y) x =
      g x * generator b σ f x + f x * generator b σ g x + cross σ f g x := by
  have h₁ : (∑ i, b x i * cd (fun y => f y*g y) i x) =
      g x * (∑ i, b x i * cd f i x) + f x * (∑ i, b x i * cd g i x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [cd_mul (hf.differentiable (by decide)) (hg.differentiable (by decide))]
    ring
  have h₂ : (∑ i, ∑ j, cov σ x i j * cd (cd (fun y => f y*g y) i) j x) =
      g x * (∑ i, ∑ j, cov σ x i j * cd (cd f i) j x) +
      f x * (∑ i, ∑ j, cov σ x i j * cd (cd g i) j x) +
      (∑ i, ∑ j, cov σ x i j * (cd f i x * cd g j x + cd f j x * cd g i x)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cd_twice hf hg]
    ring
  change (∑ i, b x i * cd (fun y => f y*g y) i x) +
    (∑ i, ∑ j, cov σ x i j * cd (cd (fun y => f y*g y) i) j x)/2 = _
  rw [h₁,h₂]
  unfold generator cross cov cd
  ring

end

section

structure Potential {d : ℕ} (g : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  grad : ∀ i x, |cd g i x| ≤ 1
  osc : ∀ x y, |g x - g y| ≤ d*‖x-y‖
  subharm : ∀ x, 0 ≤ lap g x
  elliptic : ∀ (a : Fin d → Fin d → ℝ) (C : ℝ),
    (∀ ξ : Point d, C*(∑ i, (ξ i)^2) ≤ ∑ k, (∑ i, ξ i * a i k)^2) →
    ∀ x, C*lap g x ≤ ∑ i, ∑ j, (∑ k, a i k * a j k) * cd (cd g i) j x

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {g : Point d → ℝ}

lemma cd_shift (f : Point d → ℝ) (z : Point d) (i : Fin d) :
    cd (fun x => f (x+z)) i = fun x => cd f i (x+z) := by
  ext x
  unfold cd coordinateDerivative
  simp only [add_right_comm x _ z]

lemma lap_shift (f : Point d → ℝ) (z x : Point d) :
    lap (fun x => f (x+z)) x = lap f (x+z) := by simp only [lap, cd_shift]

lemma Potential.shift (hg : Potential g) (z : Point d) :
    Potential (fun x => g (x+z)) := by
  refine ⟨hg.smooth.comp (contDiff_id.add contDiff_const),?_,?_,?_,?_⟩
  · intro i x
    rw [cd_shift]
    exact hg.grad _ _
  · intro x y
    simpa using hg.osc (x+z) (y+z)
  · intro x
    rw [lap_shift]
    exact hg.subharm _
  intro a C ha x
  simp only [lap_shift, cd_shift]
  exact hg.elliptic a C ha _

lemma Potential.center (hg : Potential g) : Potential (fun x => g x - g 0) := by
  have hf := hg.smooth.differentiable (by decide)
  refine ⟨hg.smooth.sub contDiff_const,?_,?_,?_,?_⟩
  · intro i x
    rw [cd_minus hf]
    exact hg.grad _ _
  · intro x y
    simpa using hg.osc x y
  · intro x
    simp only [lap, cd_minus hf]
    exact hg.subharm _
  intro a C ha x
  simp only [lap, cd_minus hf]
  exact hg.elliptic a C ha _

lemma Elliptic.gen_lower (h : Elliptic L C D M b σ) (hg : Potential g) (x : Point d) :
    C*lap g x / 2 - d*(M + L*d*‖x‖) ≤ generator b σ g x := by
  have h₁ := sum_abs_bound (fun i => show |b x i * cd g i x| ≤ M+L*d*‖x‖ by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.grad _ _)).trans (h.drift_bound _ _))
  change _ ≤ (∑ i, b x i * cd g i x) + (∑ i, ∑ j, (∑ k, σ x i k * σ x j k) *
    cd (cd g i) j x)/2
  linarith [(abs_le.mp h₁).1,hg.elliptic (σ x) C (h.pos x) x]

lemma Elliptic.cross_bound (h : Elliptic L C D M b σ) (hg : Potential g)
    (he : 0 < e) (he' : e ≤ 1) (x : Point d) :
    |cross σ (cut e) g x| ≤ d*(d*(d*(D*D)*12))/2 := by
  have h₁ : ∀ i, |cd (cut e) i x| ≤ 6 := by
    intro i
    apply (cut_first_bound he x i).trans
    exact (mul_le_of_le_one_right (by positivity) (frac_abs _ _)).trans (by linarith)
  have h₂ : ∀ i j, |cd (cut e) i x * cd g j x| ≤ 6 := by
    intro i j
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.grad _ _)).trans (h₁ i)
  unfold cross
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_abs_bound
  intro i
  apply sum_abs_bound
  intro j
  rw [abs_mul]
  apply mul_le_mul (h.cov_bound x i j) _ (abs_nonneg _) (by have := h.dp; positivity)
  exact (abs_add_le _ _).trans (by linarith [h₂ i j,h₂ j i])

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {g : Point d → ℝ}

noncomputable def test (e : ℝ) (g : Point d → ℝ) (x : Point d) := cut e x * (g x - g 0)

noncomputable def loss (d : ℕ) (L D M e : ℝ) :=
  d*exp (1/e)*(scaleErr d L D M*e) + d*(M + L*d*exp (1/e)) + d*(d*(d*(D*D)*12))/2

lemma scale_nonneg (d : ℕ) (hL : 0 < L) (hD : 0 < D) (hM : 0 < M) :
    0 ≤ scaleErr d L D M := by
  unfold scaleErr
  positivity

lemma loss_nonneg (d : ℕ) (hL : 0 < L) (hD : 0 < D) (hM : 0 < M) (he : 0 < e) :
    0 ≤ loss d L D M e := by
  unfold loss scaleErr
  positivity

lemma Potential.test_smooth (hg : Potential g) (e : ℝ) :
    ContDiff ℝ 2 (test e g) :=
  (cut_smooth e).mul (hg.smooth.sub contDiff_const)

lemma test_compact (g : Point d → ℝ) (he : 0 < e) :
    HasCompactSupport (test e g) :=
  (cut_compact he).mul_right (f' := fun x => g x - g 0)

lemma Potential.test_bound (hg : Potential g) (he : 0 < e) (x : Point d) :
    |test e g x| ≤ d*exp (1/e) := by
  by_cases hx : ‖x‖ ≤ exp (1/e)
  · rw [test,abs_mul,abs_of_nonneg (cut_nonneg e x)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (cut_le he x)).trans
    simpa using (hg.osc x 0).trans (mul_le_mul_of_nonneg_left
      (show ‖x-(0:Point d)‖ ≤ exp (1/e) by simpa using hx) (Nat.cast_nonneg _))
  simp only [test,cut,cut_out he x (not_le.mp hx),zero_pow (by decide : 3 ≠ 0),zero_mul,abs_zero]
  positivity

lemma cut_gen_out (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ) (he : 0 < e)
    (x : Point d) (hx : exp (1/e) < ‖x‖) : generator b σ (cut e) x = 0 := by
  change (∑ i, b x i * cd (cut e) i x) + (∑ i, ∑ j, cov σ x i j *
    cd (cd (cut e) i) j x)/2 = 0
  simp only [cut_second]
  simp only [cut_cd,cut_out he x hx]
  simp

lemma Elliptic.test_lower (h : Elliptic L C D M b σ) (hg : Potential g)
    (he : 0 < e) (he' : e ≤ 1) (x : Point d) :
    C/2*(cut e x * lap g x) - loss d L D M e ≤ generator b σ (test e g) x := by
  let f := fun x => g x - g 0
  have hL := h.lp
  have hM := h.mp
  have hD := h.dp
  have hf : Potential f := hg.center
  have ha : lap f x = lap g x := by simp only [f,lap,cd_minus (hg.smooth.differentiable (by decide))]
  unfold test loss
  rw [prod_gen (cut_smooth e) hf.smooth]
  have h₃ := (abs_le.mp (h.cross_bound hf he he' x)).1
  by_cases hx : ‖x‖ ≤ exp (1/e)
  · have hx' : |f x| ≤ d*exp (1/e) := by
      have hb := hg.osc x 0
      rw [sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    have h₁ : |f x * generator b σ (cut e) x| ≤ d*exp (1/e)*(scaleErr d L D M*e) := by
      rw [abs_mul]
      exact mul_le_mul hx' (h.cut_gen he he' x) (abs_nonneg _) (by positivity)
    have h₂ := h.gen_lower hf x
    rw [ha] at h₂
    have h₄ : cut e x * (d*(M + L*d*‖x‖)) ≤ d*(M + L*d*exp (1/e)) := by
      apply (mul_le_of_le_one_left (by positivity) (cut_le he x)).trans
      gcongr
    linarith only [h₃,h₄,(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left h₂ (cut_nonneg e x)]
  have hz : cut e x = 0 := by simp [cut,cut_out he x (not_le.mp hx)]
  rw [cut_gen_out b σ he x (not_le.mp hx),hz]
  have h₁ : 0 ≤ d*exp (1/e)*(scaleErr d L D M*e) := by unfold scaleErr; positivity
  have h₂ : 0 ≤ d*(M + L*d*exp (1/e)) := by positivity
  linarith only [h₁,h₂,h₃]

end

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E} {U : Set E}

noncomputable abbrev times (T : ℝ≥0) := (volume : Measure ℝ).restrict (Icc 0 (T:ℝ))

noncomputable def sample (X : ℝ≥0 → Ω → E) (w : ℝ × Ω) := X w.1.toNNReal w.2

noncomputable def occupation (P : Measure Ω) (X : ℝ≥0 → Ω → E) (T : ℝ≥0) :=
  ((times T).prod P).map (sample X)

omit [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] in
lemma occ_finite (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E) (T : ℝ≥0) :
    IsFiniteMeasure (occupation P X T) := by
  unfold occupation
  infer_instance

lemma sample_meas (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω)) :
    Measurable (sample X) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t : ℝ => X t.toNNReal)
    (fun ω => (hc ω).comp continuous_real_toNNReal) (fun _ => hm _)

lemma times_const (T : ℝ≥0) (c : ℝ) : (∫ _t, c ∂times T) = T*c := by
  rw [times,setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left T.coe_nonneg,smul_eq_mul]

lemma occ_mass (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    (occupation P X T).real univ = T := by
  rw [Measure.real, occupation, Measure.map_apply (sample_meas hm hc) MeasurableSet.univ,
    preimage_univ]
  rw [← univ_prod_univ,Measure.prod_prod,measure_univ (μ := P),mul_one,Measure.restrict_apply_univ]
  change volume.real (Icc (0:ℝ) T) = _
  rw [Real.volume_real_Icc,sub_zero,max_eq_left T.coe_nonneg]

lemma occ_time (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω))
    (T : ℝ≥0) {f : E → ℝ} (hf : Measurable f) (hi : Integrable f (occupation P X T)) :
    (∫ x, f x ∂occupation P X T) =
      ∫ t, ∫ ω, f (X t.toNNReal ω) ∂P ∂times T := by
  have hs := sample_meas hm hc
  rw [occupation, integral_map hs.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hi.comp_measurable hs)

lemma occ_path (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω))
    (T : ℝ≥0) {f : E → ℝ} (hf : Measurable f) (hi : Integrable f (occupation P X T)) :
    (∫ x, f x ∂occupation P X T) =
      ∫ ω, ∫ t, f (X t.toNNReal ω) ∂times T ∂P := by
  have hs := sample_meas hm hc
  rw [occupation, integral_map hs.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm _ (hi.comp_measurable hs)

lemma occ_set (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (hU : MeasurableSet U) :
    (occupation P X T).real U = ∫ ω, occupiedTime X U T ω ∂P := by
  let := occ_finite P X T
  have h := occ_path hm hc T (measurable_const.indicator hU)
    ((integrable_const (μ := occupation P X T) (1:ℝ)).indicator hU)
  rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one] at h
  simpa only [occupiedTime,Set.indicator] using h

omit [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] [MeasurableSpace E] in
lemma occ_nonneg (X : ℝ≥0 → Ω → E) (U : Set E) (T : ℝ≥0) (ω : Ω) :
    0 ≤ occupiedTime X U T ω := by
  unfold occupiedTime
  apply integral_nonneg
  intro t
  simp only [Pi.zero_apply]
  split <;> norm_num

lemma occ_integrable (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (hU : MeasurableSet U) :
    Integrable (occupiedTime X U T) P := by
  let := occ_finite P X T
  have hi := (((integrable_const (μ := occupation P X T) (1:ℝ)).indicator hU).comp_measurable
    (sample_meas hm hc)).integral_prod_right
  apply hi.congr
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : X t.toNNReal ω ∈ U <;> simp [sample,h]

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → Point d}

lemma compact_int {f : Point d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    Integrable (fun ω => f (X t ω)) P := by
  obtain ⟨B,hB⟩ := hf.bounded_above_of_compact_support hs
  exact (integrable_const B).mono' (hf.measurable.comp (hm t)).aestronglyMeasurable
    (Eventually.of_forall fun ω => hB (X t ω))

lemma Elliptic.identity (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    {f : Point d → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (T : ℝ≥0) :
    (∫ x, generator b σ f x ∂occupation P X T) = (∫ ω, f (X T ω) ∂P) - f 0 := by
  let := occ_finite P X T
  obtain ⟨hm,hc,h₀,ht⟩ := hX
  have he := (ht f hf hs).2 0 T zero_le univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at he
  have hz : (∫ ω, testProcess b σ X f 0 ω ∂P) = 0 := by
    simp [testProcess]
  have hg := h.gen_int hf hs (occupation P X T)
  rw [occ_path hm hc T (h.gen_meas hf) hg]
  have h₁ := compact_int hf.continuous hs P hm T
  have h₂ := compact_int hf.continuous hs P hm 0
  have h₃ := (hg.comp_measurable (sample_meas hm hc)).integral_prod_right
  have hf₀ : (∫ ω, f (X 0 ω) ∂P) = f 0 := by
    calc
      _ = ∫ _ω, f 0 ∂P := integral_congr_ae (h₀.mono fun ω hw => by rw [hw])
      _ = f 0 := by simp
  rw [← hf₀, ← integral_sub h₁ h₂]
  symm
  apply eq_of_sub_eq_zero
  exact (integral_sub (h₁.sub h₂) h₃).symm.trans (he.trans hz)

lemma Elliptic.cut_floor (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    (he : 0 < e) (he' : e ≤ 1) (T : ℝ≥0) :
    1 - scaleErr d L D M * e * T ≤ ∫ ω, cut e (X T ω) ∂P := by
  let := occ_finite P X T
  have hg := h.gen_int (cut_smooth e) (cut_compact he) (occupation P X T)
  have hlo := integral_mono (integrable_const _) hg (show
    (fun _ => -(scaleErr d L D M * e)) ≤ generator b σ (cut e) from
      fun x => (abs_le.mp (h.cut_gen he he' x)).1)
  rw [integral_const,occ_mass P hX.1 hX.2.1,smul_eq_mul,
    h.identity hX (cut_smooth e) (cut_compact he),cut_zero] at hlo
  linarith

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → Point d}

lemma cut_int (he : 0 < e) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable (cut e) μ :=
  (cut_smooth _).continuous.integrable_of_hasCompactSupport (cut_compact he)

lemma Elliptic.missing (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    (he : 0 < e) (he' : e ≤ 1) (T : ℝ≥0) :
    (T:ℝ) - (∫ x, cut e x ∂occupation P X T) ≤ scaleErr d L D M * T^2 * e := by
  let := occ_finite P X T
  have hi := cut_int he (occupation P X T)
  rw [occ_time hX.1 hX.2.1 T (cut_smooth e).continuous.measurable hi]
  have H := (hi.comp_measurable (sample_meas hX.1 hX.2.1)).integral_prod_left
  have hb : ∀ᵐ t ∂times T, 1 - scaleErr d L D M * e * T ≤
      ∫ ω, cut e (X t.toNNReal ω) ∂P := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))]
      with t ht
    apply le_trans _ (h.cut_floor hX he he' t.toNNReal)
    have hp := scale_nonneg d h.lp h.dp h.mp
    have hu : (t.toNNReal:ℝ) ≤ T := by
      rw [Real.coe_toNNReal _ ht.1]
      exact ht.2
    gcongr
  have hl := integral_mono_ae (integrable_const (1 - scaleErr d L D M * e * T)) H hb
  rw [times_const] at hl
  simp only [Function.comp_apply,sample] at hl
  linarith

noncomputable def lapBudget (d : ℕ) (L C D M e : ℝ) (T : ℝ≥0) :=
  (2*(d*exp (1/e)) + T*loss d L D M e)/(C/2)

lemma weighted_int {g : Point d → ℝ} (hg : Potential g) (he : 0 < e)
    (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable (fun x => cut e x * lap g x) μ :=
  ((cut_smooth _).continuous.mul (lap_cont hg.smooth)).integrable_of_hasCompactSupport
    ((cut_compact he).mul_right (f' := lap g))

lemma Elliptic.budget (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    (he : 0 < e) (he' : e ≤ 1) (T : ℝ≥0) {g : Point d → ℝ} (hg : Potential g) :
    (∫ x, cut e x * lap g x ∂occupation P X T) ≤ lapBudget d L C D M e T := by
  let := occ_finite P X T
  have hi := weighted_int hg he (occupation P X T)
  have ht := test_compact g he
  have hj := h.gen_int (hg.test_smooth e) ht (occupation P X T)
  have hl := integral_mono ((hi.const_mul (C/2)).sub (integrable_const (loss d L D M e))) hj
    (h.test_lower hg he he')
  have heq := h.identity hX (hg.test_smooth e) ht T
  rw [heq] at hl
  have h₁ := integral_sub (hi.const_mul (C/2)) (integrable_const (loss d L D M e))
  rw [integral_const_mul, integral_const, occ_mass P hX.1 hX.2.1, smul_eq_mul] at h₁
  have hu := integral_mono (compact_int (hg.test_smooth e).continuous ht P hX.1 T)
    (integrable_const (d*exp (1/e))) (fun ω => (abs_le.mp (hg.test_bound he (X T ω))).2)
  simp only [integral_const,probReal_univ,one_smul] at hu
  unfold lapBudget
  rw [le_div_iff₀ (half_pos h.cp)]
  have h₂ := (abs_le.mp (hg.test_bound he 0)).1
  simp only [Pi.sub_apply] at hl
  linarith only [h₁,h₂,hl,hu]

end

section

variable {d : ℕ}

noncomputable def pairing (v w : Point d) : ℝ := ∑ i, v i * w i

lemma pairing_sub (v x y : Point d) : pairing v (x-y) = pairing v x - pairing v y := by
  simp [pairing,mul_sub,Finset.sum_sub_distrib]

lemma pairing_add (v x y : Point d) : pairing v (x+y) = pairing v x + pairing v y := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

lemma pairing_smul (v x : Point d) (r : ℝ) : pairing v (r • x) = r * pairing v x := by
  simp [pairing,Finset.mul_sum,mul_left_comm]

lemma pairing_flip (v w : Point d) : pairing v w = pairing w v := by
  simp [pairing,mul_comm]

lemma pairing_cont : Continuous (fun p : Point d × Point d => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

lemma pairing_axis (v : Point d) (i : Fin d) : pairing v (axis i) = v i := by
  simp [pairing,axis_value]

lemma pairing_bound {v : Point d} (hv : ∀ i, |v i| ≤ 1) (x : Point d) :
    |pairing v x| ≤ d*‖x‖ := by
  apply sum_abs_bound
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (coordinate_abs _ _)

structure Ensemble (d : ℕ) (ι : Type*) where
  p : ι → Point d
  a : ι → ℝ
  B : ℝ
  hp : ∀ k i, |p k i| ≤ 1
  hB : 0 < B

variable {ι : Type*} [Fintype ι] [Nonempty ι]

namespace Ensemble

noncomputable def score (F : Ensemble d ι) (x : Point d) (k : ι) :=
  F.a k + pairing (F.p k) x

noncomputable def Z (F : Ensemble d ι) (x : Point d) :=
  ∑ k, exp (F.B * F.score x k)

noncomputable def soft (F : Ensemble d ι) (x : Point d) := log (F.Z x)/F.B

noncomputable def wt (F : Ensemble d ι) (x : Point d) (k : ι) :=
  exp (F.B * (F.score x k - F.soft x))

noncomputable def avg (F : Ensemble d ι) (x : Point d) : Point d :=
  fun i => ∑ k, F.wt x k * F.p k i

variable (F : Ensemble d ι) (x : Point d)

lemma Z_pos : 0 < F.Z x :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

omit [Nonempty ι] in
lemma wt_pos (k : ι) : 0 < F.wt x k := exp_pos _

lemma wt_eq (k : ι) : F.wt x k = exp (F.B * F.score x k)/F.Z x := by
  rw [wt,soft,mul_sub,mul_div_cancel₀ _ F.hB.ne',exp_sub,exp_log (F.Z_pos x)]

lemma wt_sum : ∑ k, F.wt x k = 1 := by
  simp only [F.wt_eq, ← Finset.sum_div]
  exact div_self (F.Z_pos x).ne'

lemma avg_bound (i : Fin d) : |F.avg x i| ≤ 1 := by
  unfold avg
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← F.wt_sum x]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_of_pos (F.wt_pos x k)]
  exact mul_le_of_le_one_right (F.wt_pos x k).le (F.hp k i)

lemma soft_smooth : ContDiff ℝ 2 F.soft := by
  have hz : ContDiff ℝ 2 F.Z := by
    unfold Z score pairing
    fun_prop
  exact (hz.log (fun x => (F.Z_pos x).ne')).div_const _

omit [Fintype ι] [Nonempty ι] in
lemma score_line (k : ι) (i : Fin d) :
    HasDerivAt (fun t : ℝ => F.score (x+t • axis i) k) (F.p k i) 0 := by
  simp only [score, pairing_add, pairing_smul, pairing_axis]
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (F.p k i)).const_add
    (pairing (F.p k) x)).const_add (F.a k))

end Ensemble

end

section

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
namespace Ensemble
variable (F : Ensemble d ι)

lemma Z_line (i : Fin d) (x : Point d) :
    HasDerivAt (fun t : ℝ => F.Z (x+t • axis i)) (F.Z x * (F.B * F.avg x i)) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => ((F.score_line x k i).const_mul F.B).exp)
  convert h using 1 <;> try rfl
  simp only [zero_smul,add_zero,avg,F.wt_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hp := F.Z_pos x
  field_simp

lemma soft_line (i : Fin d) (x : Point d) :
    HasDerivAt (fun t : ℝ => F.soft (x+t • axis i)) (F.avg x i) 0 := by
  have hz : F.Z (x + (0:ℝ) • axis i) ≠ 0 := by simpa using (F.Z_pos x).ne'
  have h := ((F.Z_line i x).log hz).div_const F.B
  convert h using 1 <;> try rfl
  simp only [zero_smul,add_zero]
  have hp := F.Z_pos x
  have hb := F.hB
  field_simp

lemma soft_cd (i : Fin d) : cd F.soft i = fun x => F.avg x i :=
  funext fun x => (F.soft_line i x).deriv

lemma wt_line (k : ι) (i : Fin d) (x : Point d) :
    HasDerivAt (fun t : ℝ => F.wt (x+t • axis i) k)
      (F.wt x k * (F.B * (F.p k i - F.avg x i))) 0 := by
  have h := (((F.score_line x k i).sub (F.soft_line i x)).const_mul F.B).exp
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply,zero_smul,add_zero,wt]

lemma soft_cd₂ (i j : Fin d) (x : Point d) :
    cd (cd F.soft i) j x = ∑ k, F.B * F.wt x k * ((F.p k i-F.avg x i)*(F.p k j-F.avg x j)) := by
  have ha (y : Point d) : F.avg y i =
      F.avg x i + ∑ k, F.wt y k * (F.p k i - F.avg x i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,F.wt_sum,one_mul]
    unfold avg
    ring
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (F.wt_line k j x).mul_const (F.p k i - F.avg x i))).const_add (F.avg x i)
  rw [soft_cd, show (fun y => F.avg y i) = _ from funext ha]
  apply hd.deriv.trans
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma soft_lap (x : Point d) : lap F.soft x =
    ∑ k, F.B*F.wt x k * (∑ i, (F.p k i-F.avg x i)^2) := by
  simp only [lap,soft_cd₂,Finset.mul_sum,sq]
  exact Finset.sum_comm

lemma soft_lap_nonneg (x : Point d) : 0 ≤ lap F.soft x := by
  rw [soft_lap]
  have hB := F.hB
  apply Finset.sum_nonneg
  intro k _
  have hk := F.wt_pos x k
  positivity

end Ensemble

end

section

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
namespace Ensemble

lemma variance (v : Point d) (a : Fin d → Fin d → ℝ) :
    (∑ k, (∑ i, v i*a i k)^2) =
      ∑ i, ∑ j, (∑ k, a i k*a j k)*(v i*v j) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable (F : Ensemble d ι)

lemma elliptic (a : Fin d → Fin d → ℝ) (C : ℝ)
    (ha : ∀ v : Point d, C * (∑ i, v i^2) ≤ ∑ k, (∑ i, v i * a i k)^2)
    (x : Point d) :
    C*lap F.soft x ≤ ∑ i, ∑ j, (∑ k, a i k * a j k) * cd (cd F.soft i) j x := by
  rw [soft_lap,Finset.mul_sum]
  calc
    _ ≤ ∑ k, F.B*F.wt x k *
        (∑ i, ∑ j, (∑ l, a i l*a j l)*((F.p k i-F.avg x i)*(F.p k j-F.avg x j))) := by
      apply Finset.sum_le_sum
      intro k _
      have h := ha (F.p k - F.avg x)
      rw [variance] at h
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg F.hB.le (F.wt_pos x k).le)
    _ = _ := by
      simp only [soft_cd₂,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [Fintype ι] [Nonempty ι] in
lemma score_diff (x y : Point d) (k : ι) :
    F.score y k - F.score x k = pairing (F.p k) (y-x) := by
  rw [score,score,pairing_sub]
  ring

omit [Nonempty ι] in
lemma tangent_term (x y : Point d) (k : ι) :
    F.wt x k * (F.B * (pairing (F.p k) (y-x) - (F.soft y - F.soft x)) + 1)
      ≤ F.wt y k := by
  rw [← F.score_diff x y k]
  apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (F.wt_pos x k).le).trans
  unfold wt
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

omit [Nonempty ι] in
lemma avg_pairing (x v : Point d) :
    pairing (F.avg x) v = ∑ k, F.wt x k * pairing (F.p k) v := by
  simp only [pairing,avg,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma tangent (x y : Point d) :
    pairing (F.avg x) (y-x) ≤ F.soft y - F.soft x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => F.tangent_term x y k)
  have he : ∀ k, F.wt x k * (F.B * (pairing (F.p k) (y-x) - (F.soft y - F.soft x)) + 1) =
      F.B * (F.wt x k * pairing (F.p k) (y-x)) -
      F.wt x k * (F.B*(F.soft y - F.soft x)) + F.wt x k := by intro k; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,F.wt_sum,one_mul,← F.avg_pairing] at h
  apply le_of_mul_le_mul_left _ F.hB
  linarith

lemma potential : Potential F.soft := by
  refine ⟨F.soft_smooth,?_,?_,F.soft_lap_nonneg,F.elliptic⟩
  · intro i x
    rw [F.soft_cd]
    exact F.avg_bound x i
  intro x y
  have h₁ := (abs_le.mp (pairing_bound (F.avg_bound y) (x-y))).1
  have h₂ := (abs_le.mp (pairing_bound (F.avg_bound x) (y-x))).1
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨h₁.trans (F.tangent y x),by linarith [F.tangent x y]⟩

end Ensemble

end

section

variable {d : ℕ}

def Corner (g : Point d → ℝ) (τ : ℝ) (y p q : Point d) : Prop :=
  ∀ v : Point d, max (pairing p v) (pairing q v) - τ ≤ g (y+v) - g y

namespace Ensemble
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (F : Ensemble d ι)

lemma le_soft (x : Point d) (k : ι) : F.score x k ≤ F.soft x := by
  rw [soft, le_div_iff₀ F.hB, mul_comm, le_log_iff_exp_le (F.Z_pos x)]
  exact Finset.single_le_sum (f := fun j => exp (F.B * F.score x j))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ _)

lemma soft_le (x : Point d) (k : ι) (hk : ∀ j, F.score x j ≤ F.score x k) :
    F.soft x ≤ F.score x k + log (Fintype.card ι) / F.B := by
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  have h₁ : F.Z x ≤ (Fintype.card ι:ℝ) * exp (F.B * F.score x k) := by
    calc
      _ ≤ ∑ _j : ι, exp (F.B*F.score x k) := by
        apply Finset.sum_le_sum
        intro j _
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hk j) F.hB.le)
      _ = _ := by simp
  have h₂ := log_le_log (F.Z_pos x) h₁
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp] at h₂
  unfold soft
  have hp := F.hB
  field_simp
  linarith

lemma corner (x : Point d) (k l : ι) (hk : ∀ j, F.score x j ≤ F.score x k)
    (hl : F.score x l = F.score x k) {τ : ℝ}
    (hτ : log (Fintype.card ι)/F.B ≤ τ) :
    Corner F.soft τ x (F.p k) (F.p l) := by
  intro v
  have h₁ := F.le_soft (x+v) k
  have h₂ := F.le_soft (x+v) l
  have h₃ := F.soft_le x k hk
  simp only [score,pairing_add] at h₁ h₂
  unfold score at hl h₃
  rw [sub_le_iff_le_add,max_le_iff]
  constructor <;> linarith

end Ensemble

end

section

variable {d : ℕ} {ι J : Type*} [Fintype ι] [Fintype J] {τ δ : ℝ}

def Tangent (g : Point d → ℝ) : Prop :=
  ∀ x y, pairing (fun i => cd g i x) (y-x) ≤ g y - g x

lemma soft_tangent [Nonempty ι] (F : Ensemble d ι) : Tangent F.soft := by
  intro x y
  simp only [F.soft_cd]
  exact F.tangent x y

/-- Optimize the assignment of all the centers plus a free position.
At a center the free position may swap with it without changing the
value. The two corresponding slopes are distinct by injectivity. -/
lemma assignment (u : ι → Point d) (p : J → Point d) (hp : ∀ k i, |p k i| ≤ 1)
    (hs : ∀ k l : J, k ≠ l → δ ≤ ‖p k - p l‖)
    (hn : Fintype.card ι < Fintype.card J) (hτ : 0 < τ) :
    ∃ g : Point d → ℝ, Potential g ∧ Tangent g ∧ ∀ i, ∃ a b : Point d,
      δ ≤ ‖a-b‖ ∧ Corner g τ (u i) a b := by
  classical
  let A := Option ι ↪ J
  have hA : Nonempty A :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hn)
  let B := |log (Fintype.card A)| / τ + 1
  have hB : 0 < B := by unfold B; positivity
  have hlog : log (Fintype.card A) / B ≤ τ := by
    rw [div_le_iff₀ hB]
    unfold B
    rw [mul_add, mul_div_cancel₀ _ hτ.ne',mul_one]
    linarith [le_abs_self (log (Fintype.card A))]
  let F : Ensemble d A :=
    ⟨fun α₀ => p (α₀ none), fun α₀ => ∑ j, pairing (p (α₀ (some j))) (u j),
      B,fun _ => hp _,hB⟩
  refine ⟨F.soft,F.potential,soft_tangent F,?_⟩
  intro i
  obtain ⟨α₀,_,hα₀⟩ := Finset.exists_max_image Finset.univ (F.score (u i)) Finset.univ_nonempty
  let e := Equiv.swap (none : Option ι) (some i)
  let ρ : A := e.toEmbedding.trans α₀
  have hρ : ρ none = α₀ (some i) := by
    change α₀ (Equiv.swap none (some i) none) = _
    rw [Equiv.swap_apply_left]
  have he : F.score (u i) ρ = F.score (u i) α₀ := by
    let v : Option ι → Point d := fun j => Option.elim j (u i) u
    have hv : ∀ j, v (e j) = v j := by
      rintro (_ | j)
      · simp [v,e]
      by_cases hj : j = i
      · subst j
        simp [v,e]
      rw [show e (some j) = some j from Equiv.swap_apply_of_ne_of_ne
        (by simp) (by simp [hj])]
    have hd (α : A) : F.score (u i) α = ∑ j, pairing (p (α j)) (v j) := by
      rw [Fintype.sum_option,add_comm]
      rfl
    rw [hd,hd,← Equiv.sum_comp e (fun j => pairing (p (α₀ j)) (v j))]
    exact Finset.sum_congr rfl fun j _ => by rw [hv]; rfl
  refine ⟨F.p α₀,F.p ρ,?_,F.corner _ α₀ ρ (fun j => hα₀ j (Finset.mem_univ j)) he hlog⟩
  apply hs
  rw [hρ]
  exact α₀.injective.ne (by simp)

end

section

variable {d N : ℕ} {τ : ℝ}

noncomputable def lattice (k : Fin d → Fin N) : Point d :=
  fun i => ((k i).val : ℝ) / N

lemma lattice_bound (hN : 0 < N) (k : Fin d → Fin N) (i : Fin d) : |lattice k i| ≤ 1 := by
  rw [lattice,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (k i).isLt.le

lemma lattice_sep (hN : 0 < N) (k l : Fin d → Fin N) (hne : k ≠ l) :
    1/(N:ℝ) ≤ ‖lattice k - lattice l‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hj : (k i).val ≠ (l i).val := fun h => hi (Fin.ext h)
  apply le_trans _ (coordinate_abs (lattice k - lattice l) i)
  rw [Pi.sub_apply,lattice,lattice,← sub_div,abs_div,
    abs_of_pos (show (0:ℝ) < N by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne hj with h|h
  · have he : ((k i).val:ℝ)+1 ≤ (l i).val := by exact_mod_cast h
    linarith [neg_le_abs (((k i).val:ℝ)-(l i).val)]
  have he : ((l i).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast h
  linarith [le_abs_self (((k i).val:ℝ)-(l i).val)]

lemma corner_family (hN : 0 < N) (s : Finset (Point d)) (hs : s.card < N^d)
    (hτ : 0 < τ) :
    ∃ g : Point d → ℝ, Potential g ∧ Tangent g ∧ ∀ y ∈ s, ∃ p q : Point d,
      1/(N:ℝ) ≤ ‖p-q‖ ∧ Corner g τ y p q := by
  classical
  obtain ⟨g,hg,ht,h⟩ := assignment (fun i : s => i.val) (lattice (d := d) (N := N))
    (lattice_bound hN) (lattice_sep hN) (by simpa using hs) hτ
  exact ⟨g,hg,ht,fun y hy => h ⟨y,hy⟩⟩

end

section

variable {d N : ℕ} {r κ : ℝ} {K U : Set (Point d)}

lemma maximal_packing (K : Set (Point d)) (hr : 0 < r)
    (bound : ∀ s : Finset (Point d), ↑s ⊆ K →
      (↑s : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x r) → s.card < N^d) :
    ∃ s : Finset (Point d), s.card < N^d ∧
      ∀ x ∈ K, ∃ y ∈ s, ‖y-x‖ ≤ 2*r := by
  classical
  by_contra! h
  have step : ∀ n : ℕ, ∃ s : Finset (Point d), s.card = n ∧ ↑s ⊆ K ∧
      (↑s : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x r) := by
    intro n
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hK,hd⟩ := ih
      obtain ⟨x,hx,hfar⟩ := h s (bound s hK hd)
      have hn : x ∉ s := by
        intro hm
        have he := hfar x hm
        simp at he
        linarith
      refine ⟨insert x s,by rw [Finset.card_insert_of_notMem hn,hs],?_,?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hx hK
      rw [Finset.coe_insert]
      apply hd.insert
      intro y hy _
      apply disjoint_left.mpr
      intro z hz hz'
      have h₁ := Metric.mem_ball.mp hz
      have h₂ := Metric.mem_ball.mp hz'
      rw [dist_comm] at h₂
      have he := hfar y hy
      rw [← dist_eq_norm] at he
      linarith [dist_triangle y z x]
  obtain ⟨s,hs,hK,hd⟩ := step (N^d)
  exact (bound s hK hd).ne hs

lemma packing_card (hr : 0 < r) (hU : volume U < ENNReal.ofReal ((2*κ)^d))
    (he : N*r = κ) (s : Finset (Point d))
    (hs : ∀ x ∈ s, Metric.ball x r ⊆ U)
    (hd : (↑s : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x r)) :
    s.card < N^d := by
  have hu := ne_top_of_lt hU
  have ha : volume.real (⋃ x ∈ s, Metric.ball x r) < (2*κ)^d := by
    have hi := measureReal_mono (μ := volume) (iUnion₂_subset hs) hu
    apply hi.trans_lt
    have hl := (ENNReal.toReal_lt_toReal hu ENNReal.ofReal_ne_top).mpr hU
    have hk : 0 ≤ κ := he ▸ mul_nonneg (Nat.cast_nonneg _) hr.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hl
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at ha
  simp only [Measure.real,Real.volume_pi_ball _ hr,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^d),Finset.sum_const,
    nsmul_eq_mul] at ha
  rw [← he,show 2*((N:ℝ)*r) = N*(2*r) by ring,mul_pow (N:ℝ)] at ha
  exact_mod_cast lt_of_mul_lt_mul_right ha (by positivity : 0 ≤ (2*r)^d)

lemma packing (hK : IsCompact K) (hκ : 0 < κ)
    (hv : volume K < ENNReal.ofReal ((2*κ)^d)) :
    ∃ (N : ℕ) (r : ℝ) (s : Finset (Point d)), 0 < N ∧ 0 < r ∧ N*r = κ ∧
      s.card < N^d ∧ ∀ x ∈ K, ∃ y ∈ s, ‖y-x‖ ≤ 2*r := by
  obtain ⟨U,hKU,hU,hv'⟩ := K.exists_isOpen_lt_of_lt _ hv
  obtain ⟨δ,hδ,hδ'⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨N,hN⟩ := exists_nat_gt (κ/δ)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  let r := κ/N
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r < δ := by
    rw [div_lt_iff₀ hδ] at hN
    exact (div_lt_iff₀ hn).mpr (by linarith)
  have he : N*r = κ := mul_div_cancel₀ _ hn.ne'
  obtain ⟨s,hs,hc⟩ := maximal_packing K hr (N := N) (by
    intro s hsub hd
    apply packing_card hr hv' he s _ hd
    intro x hx y hy
    exact hδ' (Metric.mem_thickening_iff.mpr
      ⟨x,hsub hx,(Metric.mem_ball.mp hy).trans hsmall⟩))
  exact ⟨N,r,s,by exact_mod_cast hn,hr,he,hs,hc⟩

end

section

variable {d : ℕ}

noncomputable def dome (x : Point d) := cap (1 - sn x)

noncomputable def kernel (x : Point d) := dome x ^ 3

noncomputable def response (v : Point d) :=
  ∫ w, dome w^2 * cap (pairing v w)

lemma dome_nonneg (x : Point d) : 0 ≤ dome x := cap_nonneg _

lemma dome_le (x : Point d) : dome x ≤ 1 :=
  max_le (sub_le_self _ (sn_nonneg _)) zero_le_one

lemma dome_out (x : Point d) (hx : x ∉ Metric.closedBall (0:Point d) 1) :
    dome x = 0 := by
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact max_eq_right (by nlinarith [norm_sq_bound x])

lemma dome_cont : Continuous (dome (d := d)) :=
  (continuous_const.sub sn_smooth.continuous).max continuous_const

lemma dome_compact : HasCompactSupport (dome (d := d)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) dome_out

lemma dome_sq_compact : HasCompactSupport (fun x : Point d => dome x^2) :=
  dome_compact.comp_left (g := fun t : ℝ => t^2) (by simp)

lemma kernel_compact : HasCompactSupport (kernel (d := d)) :=
  dome_compact.comp_left (g := fun t : ℝ => t^3) (by simp)

lemma kernel_smooth : ContDiff ℝ 2 (kernel (d := d)) :=
  cap_cube_smooth.comp (contDiff_const.sub sn_smooth)

lemma kernel_cd (w : Point d) (i : Fin d) :
    cd kernel i w = -(6 * dome w^2 * w i) := by
  have h := (cap_cube_deriv _).comp (0:ℝ) ((line_sn w i).const_sub 1)
  convert h.deriv using 1 <;> try rfl
  simp only [dome,zero_smul,add_zero]
  ring

lemma response_cont : Continuous (response (d := d)) := by
  let f := fun v w : Point d => dome w^2 * cap (pairing v w)
  have hc : Continuous (Function.uncurry f) := by
    exact ((dome_cont.comp continuous_snd).pow 2).mul (pairing_cont.max continuous_const)
  have he : response (d := d) = fun v => ∫ w in Metric.closedBall (0:Point d) 1, f v w := by
    ext v
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    simp [f,dome_out w hw]
  rw [he]
  exact continuous_parametric_integral_of_continuous hc (isCompact_closedBall _ _)

lemma response_integrand (v : Point d) :
    Integrable (fun w => dome w^2 * cap (pairing v w)) := by
  have h : Continuous (fun w => pairing v w) :=
    pairing_cont.comp (continuous_const.prodMk continuous_id)
  exact ((dome_cont.pow 2).mul (h.max continuous_const)).integrable_of_hasCompactSupport
    (dome_sq_compact.mul_right (f' := fun w => cap (pairing v w)))

lemma response_pos (v : Point d) (hv : v ≠ 0) : 0 < response v := by
  have h : Continuous (fun w => pairing v w) :=
    pairing_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let a := if 0 < v i then (1:ℝ)/2 else -1/2
  have ha : 0 < a * v i := by
    unfold a
    rcases lt_or_gt_of_ne hi with hj|hj
    · rw [if_neg hj.not_gt]
      linarith
    rw [if_pos hj]
    linarith
  have hb : a^2 = 1/4 := by unfold a; split <;> norm_num
  have hd : 0 < dome (a • axis i) := by
    have he : sn (a • axis i) = a^2 := by simp [sn,axis_value]
    exact lt_max_of_lt_left (by rw [he,hb]; norm_num)
  apply integral_pos_of_integrable_nonneg_nonzero ((dome_cont.pow 2).mul (h.max continuous_const))
    (response_integrand v) (fun x => mul_nonneg (sq_nonneg _) (cap_nonneg _))
    (x := a • axis i)
  exact (mul_pos (pow_pos hd 2) (lt_max_of_lt_left (by rw [pairing_smul,pairing_axis]; exact ha))).ne'

end

section

variable {d : ℕ}

lemma response_smul (v : Point d) {r : ℝ} (hr : 0 ≤ r) :
    response (r • v) = r*response v := by
  unfold response
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have he : pairing (r • v) w = r*pairing v w := by
    rw [pairing_flip,pairing_smul,pairing_flip]
  rw [he, cap, cap, mul_left_comm]
  by_cases h : 0 ≤ pairing v w
  · rw [max_eq_left h,max_eq_left (mul_nonneg hr h)]
  rw [max_eq_right (le_of_not_ge h),max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr
    (le_of_not_ge h)),mul_zero,mul_zero,mul_zero]

lemma response_floor (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Point d, v ≠ 0 → c*‖v‖ ≤ response v := by
  let := Fin.pos_iff_nonempty.mp hd
  have hn : (Metric.sphere (0:Point d) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere (0:Point d) 1).exists_isMinOn hn
    response_cont.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hw
  refine ⟨response w,response_pos w (by intro h; simp [h] at hw),?_⟩
  intro v hv
  have hp := norm_pos_iff.mpr hv
  have h : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Point d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have he : response w ≤ response (‖v‖⁻¹ • v) := hmin h
  rw [response_smul _ (inv_nonneg.mpr hp.le),inv_mul_eq_div,le_div_iff₀ hp] at he
  exact he

lemma cd_scaled {f : Point d → ℝ} (hf : Differentiable ℝ f)
    (y w : Point d) (r : ℝ) (i : Fin d) :
    cd (fun v => f (y+r • v)) i w = r * cd f i (y+r • w) := by
  have h₀ : HasDerivAt (fun t : ℝ => f (y+r • w+t • axis i))
      (cd f i (y+r • w)) (r*0) := by rw [mul_zero]; exact cd_has hf i _
  have h := h₀.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul r)
  have he : (fun t : ℝ => f (y+r • (w+t • axis i))) =
      (fun t : ℝ => f (y+r • w+t • axis i)) ∘ (fun t : ℝ => r*t) := by
    ext t
    simp only [Function.comp_apply,smul_add,smul_smul,add_assoc]
  change deriv (fun t : ℝ => f (y+r • (w+t • axis i))) 0 = _
  rw [he]
  simpa [mul_comm] using h.deriv

lemma kernel_ibp {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    (∫ w, kernel w * cd f i w) = 6 * ∫ w, dome w^2 * w i * f w := by
  have hk := kernel_smooth (d := d)
  have h₁ := hk.differentiable (by decide)
  have h₂ := hf.differentiable (by decide)
  have a : Integrable (fun w => cd kernel i w * f w) :=
    ((cd_one hk i).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      ((cd_compact h₁ kernel_compact i).mul_right (f' := f))
  have b : Integrable (fun w => kernel w * cd f i w) :=
    (hk.continuous.mul (cd_cont hf i)).integrable_of_hasCompactSupport
      (kernel_compact.mul_right (f' := cd f i))
  have c : Integrable (fun w => kernel w * f w) :=
    (hk.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (kernel_compact.mul_right (f' := f))
  have he : (∫ w, kernel w * cd f i w) = -∫ w, cd kernel i w * f w := by
    simp only [cd_eq h₁,cd_eq h₂] at a b ⊢
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b c
      (fun x _ => h₁ x) (fun x _ => h₂ x)
  rw [he, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [kernel_cd]
  ring

end

section

variable {d : ℕ} {g : Point d → ℝ}

noncomputable def flux (g : Point d → ℝ) (y q : Point d) (r : ℝ) (w : Point d) :=
  ∑ i, r * w i * (cd g i (y+r • w)-q i)

lemma scaled_grad (hg : Potential g) (y : Point d) (r : ℝ) (i : Fin d) :
    ContDiff ℝ 1 (fun w => cd g i (y+r • w)) :=
  (cd_one hg.smooth i).comp (show ContDiff ℝ 1 (fun w : Point d => y+r • w) by fun_prop)

lemma scaled_second (hg : Potential g) (y : Point d) (r : ℝ) (i : Fin d) :
    Continuous (fun w => cd (cd g i) i (y+r • w)) :=
  (cd_cont (cd_one hg.smooth i) i).comp
    (show Continuous (fun w : Point d => y+r • w) by fun_prop)

lemma flux_coordinate (hg : Potential g) (y q : Point d) (r : ℝ) (i : Fin d) :
    r^2 * (∫ w, kernel w * cd (cd g i) i (y+r • w)) =
      6 * ∫ w, dome w^2 * (r*w i*(cd g i (y+r • w)-q i)) := by
  have hs := scaled_grad hg y r i
  have he := kernel_ibp (hs.sub (contDiff_const (c := q i))) i
  rw [cd_minus (hs.differentiable (by decide))] at he
  simp only [cd_scaled ((cd_one hg.smooth i).differentiable (by decide))] at he
  calc
    _ = r * (∫ w, kernel w * (r * cd (cd g i) i (y+r • w))) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      ring
    _ = _ := by
      rw [he,← integral_const_mul,← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      ring

lemma flux_int (hg : Potential g) (y q : Point d) (r : ℝ) :
    Integrable (fun w => dome w^2 * flux g y q r w) := by
  have hf : Continuous (flux g y q r) := by
    unfold flux
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (continuous_apply i)).mul
      ((scaled_grad hg y r i).continuous.sub continuous_const)
  exact ((dome_cont.pow 2).mul hf).integrable_of_hasCompactSupport
    (dome_sq_compact.mul_right (f' := flux g y q r))

lemma flux_identity (hg : Potential g) (y q : Point d) (r : ℝ) :
    r^2 * (∫ w, kernel w * lap g (y+r • w)) =
      6 * ∫ w, dome w^2 * flux g y q r w := by
  have hi (i : Fin d) : Integrable (fun w => kernel w * cd (cd g i) i (y+r • w)) :=
    (kernel_smooth.continuous.mul (scaled_second hg y r i)).integrable_of_hasCompactSupport
      (kernel_compact.mul_right (f' := fun w => cd (cd g i) i (y+r • w)))
  have hj (i : Fin d) : Integrable
      (fun w => dome w^2 * (r*w i*(cd g i (y+r • w)-q i))) :=
    ((dome_cont.pow 2).mul ((continuous_const.mul (continuous_apply i)).mul
      ((scaled_grad hg y r i).continuous.sub continuous_const))).integrable_of_hasCompactSupport
      (dome_sq_compact.mul_right (f' := fun w => r*w i*(cd g i (y+r • w)-q i)))
  simp only [lap,flux,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => flux_coordinate hg y q r i

end

section

variable {d N : ℕ} {g : Point d → ℝ} {y p q : Point d} {τ r c κ : ℝ}

lemma corner_flux (ht : Tangent g) (hc : Corner g τ y p q) (_hr : 0 < r) (w : Point d) :
    r * cap (pairing (p-q) w) - τ ≤ flux g y q r w := by
  let u := fun i => cd g i (y+r • w)
  have he : flux g y q r w = r*pairing u w - r*pairing q w := by
    unfold flux pairing u
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs : -(r*pairing u w) ≤ g y - g (y+r • w) := by
    have h := ht (y+r • w) y
    rw [pairing_sub,pairing_add,pairing_smul] at h
    simpa [u] using h
  have hb := hc (r • w)
  rw [pairing_smul,pairing_smul] at hb
  rw [he,cap,pairing_flip (p-q),pairing_sub,pairing_flip w p,pairing_flip w q]
  rcases max_choice (pairing p w - pairing q w) 0 with h|h
  · rw [h]
    linarith [le_max_left (r*pairing p w) (r*pairing q w)]
  rw [h]
  linarith [le_max_right (r*pairing p w) (r*pairing q w)]

noncomputable def massDome (d : ℕ) := ∫ w : Point d, dome w^2

lemma flux_lower (hg : Potential g) (ht : Tangent g) (hc : Corner g τ y p q) (hr : 0 < r) :
    r * response (p-q) - τ * massDome d ≤ ∫ w, dome w^2 * flux g y q r w := by
  have hi : Integrable (fun w : Point d => dome w^2) :=
    (dome_cont.pow 2).integrable_of_hasCompactSupport dome_sq_compact
  rw [response,massDome,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((response_integrand _).const_mul _) (hi.const_mul _)]
  apply integral_mono (((response_integrand _).const_mul _).sub (hi.const_mul _))
    (flux_int hg y q r)
  intro w
  simp only [Pi.sub_apply]
  linarith [mul_le_mul_of_nonneg_left (corner_flux ht hc hr w) (sq_nonneg (dome w))]

lemma kernel_lower (hg : Potential g) (ht : Tangent g) (hc : Corner g τ y p q)
    (hr : 0 < r) (hN : 0 < N) (hκ : N*r = κ) (hc₀ : 0 < c)
    (hres : ∀ v : Point d, v ≠ 0 → c*‖v‖ ≤ response v)
    (hτ : τ*massDome d ≤ r*c/(2*N)) (hs : 1/(N:ℝ) ≤ ‖p-q‖) :
    3*c ≤ κ*(∫ w, kernel w * lap g (y+r • w)) := by
  have hv := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/N) hs
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hs hc₀.le).trans (hres _ (norm_pos_iff.mp hv))) hr.le
  have he : r*(c*(1/N)) = 2*(r*c/(2*N)) := by ring
  have h₂ := flux_lower hg ht hc hr
  have ha := flux_identity hg y q r
  have h₃ : 3*c*r/(N:ℝ) ≤ r^2 * (∫ w, kernel w * lap g (y+r • w)) := by
    rw [show 3*c*r/(N:ℝ) = 6*(r*c/(2*N)) by ring]
    linarith only [h₁,h₂,hτ,he,ha]
  rw [div_le_iff₀ (by positivity)] at h₃
  rw [← hκ]
  apply le_of_mul_le_mul_right _ hr
  linarith only [h₃]

end

section

variable {d : ℕ} {g : Point d → ℝ} {x y : Point d} {r κ c : ℝ}

noncomputable def window (d : ℕ) := Metric.closedBall (0:Point d) 3

lemma window_compact (d : ℕ) : IsCompact (window d) := isCompact_closedBall _ _

lemma compare_average (hg : Potential g) (hr : 0 < r) (hx : ‖y-x‖ ≤ 2*r) :
    (∫ w, kernel w * lap g (y+r • w)) ≤ ∫ w in window d, lap g (x+r • w) := by
  let z := r⁻¹ • (y-x)
  have hz : ‖z‖ ≤ 2 := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_eq_div, div_le_iff₀ hr]
    exact hx
  have hc (a : Point d) : Continuous (fun w => lap g (a+r • w)) :=
    (lap_cont hg.smooth).comp (show Continuous (fun w : Point d => a+r • w) by fun_prop)
  have hi : Integrable (fun w => kernel w * lap g (y+r • w)) :=
    (kernel_smooth.continuous.mul (hc y)).integrable_of_hasCompactSupport
      (kernel_compact.mul_right (f' := fun w => lap g (y+r • w)))
  have hj := ((hc x).continuousOn.integrableOn_compact
    (μ := volume) (window_compact d)).integrable_indicator (window_compact _).measurableSet
  rw [← integral_indicator (window_compact _).measurableSet,← integral_add_right_eq_self
    ((window d).indicator (fun w => lap g (x+r • w))) z]
  apply integral_mono hi (hj.comp_add_right z)
  intro w
  dsimp only
  by_cases hw : w ∈ Metric.closedBall (0:Point d) 1
  · have hw' : w+z ∈ window d := by
      rw [window,Metric.mem_closedBall,dist_zero_right]
      rw [Metric.mem_closedBall,dist_zero_right] at hw
      linarith [norm_add_le w z]
    have he : x+r • (w+z) = y+r • w := by
      unfold z
      rw [smul_add,smul_inv_smul₀ hr.ne']
      abel
    rw [indicator_of_mem hw',he]
    exact mul_le_of_le_one_left (hg.subharm _) (pow_le_one₀ (dome_nonneg _) (dome_le _))
  rw [kernel,dome_out w hw]
  simp only [zero_pow (by decide : 3 ≠ 0),zero_mul]
  exact indicator_nonneg (fun _ _ => hg.subharm _) _

lemma barrier (K : Set (Point d)) (hK : IsCompact K) (hκ : 0 < κ)
    (hv : volume K < ENNReal.ofReal ((2*κ)^d)) (hc : 0 < c)
    (hres : ∀ v : Point d, v ≠ 0 → c*‖v‖ ≤ response v) :
    ∃ (g : Point d → ℝ) (r : ℝ), Potential g ∧
      ∀ x ∈ K, 3*c ≤ κ * ∫ w in window d, lap g (x+r • w) := by
  obtain ⟨N,r,s,hN,hr,he,hs,hcover⟩ := packing hK hκ hv
  let τ := (r*c/(2*N))/(|massDome d|+1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hl : τ*massDome d ≤ r*c/(2*N) := by
    have heq : τ*(|massDome d|+1) = r*c/(2*N) := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (show massDome d ≤ |massDome d|+1 by
      linarith [le_abs_self (massDome d)]) hτ.le).trans_eq heq
  obtain ⟨g,hg,ht,hcorner⟩ := corner_family hN s hs hτ
  refine ⟨g,r,hg,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hcover x hx
  obtain ⟨p,q,hpq,h⟩ := hcorner y hy
  exact (kernel_lower hg ht h hr hN he hc hres hl hpq).trans
    (mul_le_mul_of_nonneg_left (compare_average hg hr hxy) hκ.le)

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → Point d}
variable {g : Point d → ℝ}

noncomputable abbrev windowVol (d : ℕ) := volume.restrict (window d)

noncomputable def mix (g : Point d → ℝ) (e r : ℝ) (x w : Point d) :=
  cut e x * lap g (x+r • w)

lemma mix_int (hg : Potential g) (he : 0 < e) (r : ℝ)
    (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (mix g e r)) (μ.prod (windowVol d)) := by
  have hν : IsFiniteMeasure (windowVol d) := ⟨by
    rw [windowVol,Measure.restrict_apply_univ]
    exact (window_compact d).measure_lt_top⟩
  have hc : Continuous (Function.uncurry (mix g e r)) :=
    ((cut_smooth _).continuous.comp continuous_fst).mul
      ((lap_cont hg.smooth).comp (show Continuous
        (fun z : Point d × Point d => z.1 + r • z.2) by fun_prop))
  obtain ⟨R,hR⟩ := ((cut_compact he (d := d)).isCompact.prod (window_compact d)).exists_bound_of_continuousOn
    hc.continuousOn
  apply (integrable_const |R|).mono' hc.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le hc.norm.measurable measurable_const)).mpr
  filter_upwards with x
  filter_upwards [ae_restrict_mem (μ := volume) (window_compact d).measurableSet] with w hw
  by_cases hx : cut e x = 0
  · simp [Function.uncurry,mix,hx]
  exact (hR (x,w) ⟨subset_closure (show x ∈ Function.support (cut e) from hx),hw⟩).trans
    (le_abs_self R)

lemma Elliptic.mix_bound (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    (he : 0 < e) (he' : e ≤ 1) (T : ℝ≥0) (hg : Potential g) (r : ℝ) :
    (∫ x, ∫ w, mix g e r x w ∂windowVol d ∂occupation P X T) ≤
      volume.real (window d) * lapBudget d L C D M e T := by
  let := occ_finite P X T
  have hν : IsFiniteMeasure (windowVol d) := ⟨by
    rw [windowVol,Measure.restrict_apply_univ]
    exact (window_compact d).measure_lt_top⟩
  have hi := mix_int hg he r (occupation P X T)
  rw [integral_integral_swap hi]
  have hu : ∀ w, (∫ x, mix g e r x w ∂occupation P X T) ≤ lapBudget d L C D M e T := by
    intro w
    have hb := h.budget hX he he' T (hg.shift (r • w))
    simp only [lap_shift] at hb
    exact hb
  apply (integral_mono hi.integral_prod_right
    (integrable_const (lapBudget d L C D M e T)) hu).trans
  rw [windowVol,setIntegral_const,smul_eq_mul]

lemma mix_nonneg (hg : Potential g) (e r : ℝ) (x : Point d) :
    0 ≤ ∫ w, mix g e r x w ∂windowVol d :=
  integral_nonneg fun _ => mul_nonneg (cut_nonneg _ _) (hg.subharm _)

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → Point d}
variable {c κ : ℝ} {K : Set (Point d)}

lemma Elliptic.compact_bound (h : Elliptic L C D M b σ) (hX : SolvesMartingaleProblem P b σ X)
    (he : 0 < e) (he' : e ≤ 1) (T : ℝ≥0) (hc : 0 < c)
    (hres : ∀ v : Point d, v ≠ 0 → c*‖v‖ ≤ response v)
    (hκ : 0 < κ) (hK : IsCompact K) (hv : volume K < ENNReal.ofReal ((2*κ)^d)) :
    3*c*(occupation P X T).real K ≤
      3*c*(scaleErr d L D M*T^2*e) + κ*(volume.real (window d) * lapBudget d L C D M e T) := by
  let μ := occupation P X T
  let hm : IsFiniteMeasure μ := occ_finite P X T
  obtain ⟨g,r,hg,hbar⟩ := barrier K hK hκ hv hc hres
  have hi := (integrable_const (μ := μ) (3*c)).indicator hK.measurableSet
  have hj := (integrable_const (μ := μ) (1:ℝ)).sub (cut_int he μ)
  have hl : Integrable (fun x => ∫ w, mix g e r x w ∂windowVol d) μ :=
    (mix_int hg he r μ).integral_prod_left
  have hp : ∀ x, K.indicator (fun _ => 3*c) x ≤
      3*c*(1-cut e x) + κ*(∫ w, mix g e r x w ∂windowVol d) := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      unfold mix
      rw [integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (hbar x hx) (cut_nonneg e x)]
    rw [indicator_of_notMem hx]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cut_le he x)))
      (mul_nonneg hκ.le (mix_nonneg hg _ _ _))
  have h₁ := integral_mono hi ((hj.const_mul (3*c)).add (hl.const_mul κ)) hp
  have h₂ := integral_add (hj.const_mul (3*c)) (hl.const_mul κ)
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  rw [integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul,h₂,
    integral_const_mul,integral_const_mul,integral_sub (integrable_const _) (cut_int he μ),
    integral_const,smul_eq_mul] at h₁
  unfold μ at h₁
  rw [occ_mass P hX.1 hX.2.1,mul_one,mul_comm _ (3*c)] at h₁
  exact h₁.trans (add_le_add
    (mul_le_mul_of_nonneg_left (h.missing hX he he' T) (by positivity))
    (mul_le_mul_of_nonneg_left (h.mix_bound hX he he' T hg r) hκ.le))

lemma tiny_factor (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ R*e < η := by
  let e := min 1 (η/(|R|+1))
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,min_le_left _ _,?_⟩
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (show R < |R|+1 by linarith [le_abs_self R]) he)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ |R|+1)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end

section

variable {d : ℕ} {L C D M e : ℝ} {b : Point d → Point d} {σ : Point d → Fin d → Fin d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → Point d}

lemma occupation_small {U : Set (Point d)} (hU : MeasurableSet U) (T : ℝ≥0) {η : ℝ}
    (hη : 0 < η) (hb : ∀ K ⊆ U, IsCompact K → (occupation P X T).real K ≤ η) :
    (occupation P X T).real U ≤ η := by
  let := occ_finite P X T
  by_contra! hn
  have hv : ENNReal.ofReal η < occupation P X T U := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (occupation P X T) U)]
    exact (ENNReal.ofReal_lt_ofReal_iff (hη.trans hn)).mpr hn
  obtain ⟨K,hK,hc,hl⟩ := hU.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hv
  have hr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hl
  rw [ENNReal.toReal_ofReal hη.le] at hr
  exact (hb K hK hc).not_gt hr

lemma occupation_markov (hX : SolvesMartingaleProblem P b σ X)
    {U : Set (Point d)} (hU : MeasurableSet U) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    a * (P {ω | a < occupiedTime X U T ω}).toReal ≤ (occupation P X T).real U := by
  rw [occ_set P hX.1 hX.2.1 T hU]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (occ_nonneg X U T)) (occ_integrable P hX.1 hX.2.1 T hU) a)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (show {ω | a < occupiedTime X U T ω} ⊆
    {ω | a ≤ occupiedTime X U T ω} from by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      exact hω.le)) ha.le

lemma uniform_occupation (d : ℕ) (T : ℝ≥0) (L C D M ε h : ℝ)
    (hd : 0 < d) (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hε : 0 < ε) (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ)
        (X : ℝ≥0 → Ω → Point d),
        (∀ x y, euclideanNorm (b x - b y) ≤ L * euclideanNorm (x - y)) →
        euclideanNorm (b 0) < M →
        (∀ x i j, |σ x i j| < D) →
        (∀ i j, Measurable (fun x => σ x i j)) →
        (∀ (x ξ : Point d), C * (∑ i, (ξ i) ^ 2) ≤
          ∑ k, (∑ i, ξ i * σ x i k) ^ 2) →
        SolvesMartingaleProblem P b σ X →
        ∀ U : Set (Point d), MeasurableSet U → volume U < ENNReal.ofReal δ →
          (P {ω | h < occupiedTime X U T ω}).toReal < ε := by
  obtain ⟨c,hc,hres⟩ := response_floor hd
  have hp : 0 < 3*c*(h*ε/4) := by positivity
  obtain ⟨e,he,he',he₁⟩ := tiny_factor (3*c*(scaleErr d L D M*T^2)) hp
  obtain ⟨κ,hκ,_,hκ₁⟩ := tiny_factor (volume.real (window d)*lapBudget d L C D M e T) hp
  refine ⟨(2*κ)^d,by positivity,?_⟩
  intro Ω mΩ P pP b σ X hb hb' hσ hm hpos hX U hU hvol
  have hE : Elliptic L C D M b σ := ⟨hL,hC,hD,hM,hb,hb',hσ,hm,hpos⟩
  have hK : ∀ K ⊆ U, IsCompact K → (occupation P X T).real K ≤ h*ε/2 := by
    intro K hKU hK
    have hl := hE.compact_bound hX he he' T hc hres hκ hK ((measure_mono hKU).trans_lt hvol)
    apply le_of_mul_le_mul_left _ (show 0 < 3*c by positivity)
    linarith only [he₁,hκ₁,hl]
  have hsub := (occupation_markov hX hU T hh).trans
    (occupation_small hU T (by positivity) hK)
  apply lt_of_mul_lt_mul_left _ hh.le
  exact hsub.trans_lt (half_lt_self (by positivity))

end

section

/-! ## Large-time occupation on the line

We sample the first crossing of the occupation threshold on the
integer grid. Conditional on a past event, future mean occupation has
an upper bound asymptotic to the unconditional mean itself.
-/

noncomputable def hit (a : ℝ) := (Ioo 1 (1+a)).indicator (fun _ => (1:ℝ))

lemma hit_meas (a : ℝ) : Measurable (hit a) := measurable_const.indicator measurableSet_Ioo

lemma hit_nonneg (a x : ℝ) : 0 ≤ hit a x := indicator_nonneg (fun _ _ => zero_le_one) _

lemma hit_le (a x : ℝ) : hit a x ≤ 1 := by
  unfold hit
  by_cases hx : x ∈ Ioo 1 (1+a) <;> simp [hx]

lemma hit_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Integrable (fun x => hit a (f x)) μ := by
  apply (integrable_const (1:ℝ)).mono' ((hit_meas a).comp hf).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hit_nonneg _ _)]
  exact hit_le _ _

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

noncomputable def elapsed (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) :=
  occupiedTime B (Ioo 1 (1+a)) t

lemma elapsed_eq (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    elapsed B a t ω = ∫ s, hit a (B s.toNNReal ω) ∂times t := by
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : B s.toNNReal ω ∈ Ioo 1 (1+a) <;> simp [hit,hs]

lemma elapsed_zero (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : elapsed B a 0 ω = 0 := by
  rw [elapsed_eq]
  simp [times]

lemma elapsed_add (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    elapsed B a t ω - elapsed B a s ω =
      ∫ v in Ioc (s:ℝ) t, hit a (B v.toNNReal ω) := by
  have hd : Disjoint (Icc (0:ℝ) s) (Ioc (s:ℝ) t) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  have he : Icc (0:ℝ) t = Icc (0:ℝ) s ∪ Ioc (s:ℝ) t := by
    ext x
    have hst' : (s:ℝ) ≤ t := hst
    have hs := s.coe_nonneg
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · intro h
      rcases le_total x s with hx|hx
      · exact Or.inl ⟨h.1,hx⟩
      by_cases hx' : x = s
      · exact Or.inl ⟨h.1,hx'.le⟩
      exact Or.inr ⟨lt_of_le_of_ne hx (Ne.symm hx'),h.2⟩
    rintro (h|h)
    · exact ⟨h.1,h.2.trans hst'⟩
    exact ⟨hs.trans h.1.le,h.2⟩
  have hm : Measurable (fun v : ℝ => B v.toNNReal ω) :=
    ((hc ω).comp continuous_real_toNNReal).measurable
  rw [elapsed_eq,elapsed_eq,times,times,he,
    setIntegral_union hd measurableSet_Ioc (hit_int _ hm a) (hit_int _ hm a)]
  ring

lemma elapsed_mono (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) : elapsed B a s ω ≤ elapsed B a t ω := by
  rw [← sub_nonneg,elapsed_add hc a hst]
  exact integral_nonneg fun _ => hit_nonneg _ _

lemma elapsed_step (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ)
    (k : ℕ) (ω : Ω) : elapsed B a (k+1) ω ≤ elapsed B a k ω + 1 := by
  rw [← sub_le_iff_le_add',elapsed_add hc a (show (k:ℝ≥0) ≤ k+1 by simp)]
  have hm : Measurable (fun v : ℝ => B v.toNNReal ω) :=
    ((hc ω).comp continuous_real_toNNReal).measurable
  apply (integral_mono (hit_int _ hm a) (integrable_const (1:ℝ)) (fun _ => hit_le _ _)).trans
  rw [setIntegral_const,Real.volume_real_Ioc]
  simp

end

section

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

def pastPath (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) (t : Set.Iic u) := B t.val ω

abbrev past (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) :=
  MeasurableSpace.comap (pastPath B u) inferInstance

lemma past_eval {s u : ℝ≥0} (hs : s ≤ u) : Measurable[past B u] (B s) :=
  (measurable_pi_apply (⟨s,hs⟩ : Iic u)).comp (show Measurable[past B u] (pastPath B u) from
    Measurable.of_comap_le le_rfl)

lemma elapsed_meas [MeasurableSpace Ω] (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ) (s : ℝ≥0) :
    Measurable (elapsed B a s) := by
  have he : elapsed B a s = (fun ω => ∫ t, hit a (B t.toNNReal ω) ∂times s) :=
    funext (elapsed_eq _ _ _)
  rw [he]
  exact (StronglyMeasurable.integral_prod_left
    (f := fun t : ℝ => fun ω => hit a (B t.toNNReal ω))
    ((hit_meas a).comp (sample_meas hm hc)).stronglyMeasurable).measurable

lemma elapsed_past (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ) {s u : ℝ≥0} (hs : s ≤ u) :
    Measurable[past B u] (elapsed B a s) := by
  let X := fun t => B (min t u)
  have hm : ∀ t, Measurable[past B u] (X t) := fun t => past_eval (min_le_right t u)
  have hc' : ∀ ω, Continuous (fun t => X t ω) :=
    fun ω => (hc ω).comp (continuous_id.min continuous_const)
  have he : elapsed B a s = elapsed X a s := by
    ext ω
    rw [elapsed_eq,elapsed_eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (s:ℝ)))]
      with t ht
    have h : t.toNNReal ≤ s := by
      exact Real.toNNReal_le_iff_le_coe.mpr ht.2
    rw [show X t.toNNReal = B t.toNNReal from congrArg B (min_eq_left (h.trans hs))]
  rw [he]
  let := past B u
  exact elapsed_meas hm hc' a s

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma past_le (hm : ∀ t, Measurable (B t)) (u : ℝ≥0) : past B u ≤ mΩ :=
  (measurable_pi_lambda _ (fun t : Iic u => hm t.val)).comap_le

lemma past_indep (hB : IsBrownianReal B P) (u v : ℝ≥0) {Y : Type*} [MeasurableSpace Y]
    {f : Ω → Y} (hf : Measurable[past B u] f) :
    IndepFun f (fun ω => B (u+v) ω - B u ω) P := by
  have hi := (hB.indepFun_shift u).symm.comp measurable_id (measurable_pi_apply v)
  exact indep_of_indep_of_le_left hi hf.comap_le

end

section

noncomputable def rate (a : ℝ) (n : ℕ) :=
  if n = 0 then 1 else a*(√(2*π*n))⁻¹

noncomputable def totalRate (a : ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, rate a j

variable {a c : ℝ} {v : ℝ≥0}

lemma rate_nonneg (ha : 0 < a) (n : ℕ) : 0 ≤ rate a n := by
  unfold rate
  split <;> positivity

lemma totalRate_mono (ha : 0 < a) : Monotone (totalRate a) :=
  monotone_nat_of_le_succ (fun n => by
    rw [totalRate,totalRate,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (rate_nonneg ha n))

lemma gauss_hit (a x : ℝ) (hv : 0 < v) :
    (∫ y, hit a (x+y) ∂gaussianReal 0 v) =
      ∫ y in Ioo (1-x) (1+a-x), gaussianPDFReal 0 v y := by
  have h : (fun y => hit a (x+y)) = (Ioo (1-x) (1+a-x)).indicator (fun _ => (1:ℝ)) := by
    ext y
    have he : x+y ∈ Ioo 1 (1+a) ↔ y ∈ Ioo (1-x) (1+a-x) := by
      simp only [mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    simp [hit,indicator,he]
  rw [h, integral_indicator measurableSet_Ioo, setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,gaussianReal_apply_eq_integral _ hv.ne',ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

lemma gauss_upper (ha : 0 < a) (x : ℝ) (j : ℕ) (hv : 0 < v) (hj : (j:ℝ) ≤ v) :
    (∫ y, hit a (x+y) ∂gaussianReal 0 v) ≤ rate a j := by
  by_cases he : j = 0
  · have hi := hit_int (gaussianReal 0 v) (show Measurable (fun y : ℝ => x+y) by fun_prop) a
    apply (integral_mono hi (integrable_const (1:ℝ)) (fun _ => hit_le _ _)).trans
    simp [rate,he]
  rw [gauss_hit _ _ hv, rate,if_neg he]
  have hb (y : ℝ) : gaussianPDFReal 0 v y ≤ (√(2*π*j))⁻¹ := by
    rw [gaussianPDFReal]
    apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
    gcongr
  apply (integral_mono (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const (C := (√(2*π*j))⁻¹)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hb).trans
  rw [setIntegral_const, Real.volume_real_Ioo,smul_eq_mul,
    show 1+a-x-(1-x) = a by ring,max_eq_left ha.le]

lemma gauss_lower (ha : 0 < a) (hc : 0 < c) (hc' : c < 1) (j : ℕ)
    (hv : (1+a)^2/(2*(1-c)) < (v:ℝ)) (hj : (v:ℝ) ≤ (j:ℝ)+1) :
    c*rate a (j+1) ≤ ∫ y, hit a y ∂gaussianReal 0 v := by
  have hp : 0 < (v:ℝ) := lt_trans (by have := sub_pos.mpr hc'; positivity) hv
  have h₀ := gauss_hit a 0 (show 0 < v from hp)
  simp only [sub_zero,zero_add] at h₀
  rw [h₀,rate,if_neg (Nat.succ_ne_zero j),Nat.cast_succ]
  have hcomp : ∀ y ∈ Ioo 1 (1+a), (√(2*π*((j:ℝ)+1)))⁻¹*c ≤ gaussianPDFReal 0 v y := by
    intro y hy
    rw [gaussianPDFReal,sub_zero]
    apply mul_le_mul _ _ hc.le (by positivity)
    · gcongr
    apply le_trans _ (add_one_le_exp _)
    have h : y^2 ≤ (1+a)^2 := pow_le_pow_left₀ (by linarith [hy.1]) hy.2.le _
    rw [div_lt_iff₀ (by linarith)] at hv
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith
  apply le_trans _ (setIntegral_mono_on (integrableOn_const
    (C := (√(2*π*((j:ℝ)+1)))⁻¹*c) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) (integrable_gaussianPDFReal _ _).integrableOn
      measurableSet_Ioo hcomp)
  rw [setIntegral_const,Real.volume_real_Ioo,smul_eq_mul,add_sub_cancel_left,max_eq_left ha.le]
  exact le_of_eq (by ring)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a h : ℝ}

lemma one_time_upper (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (ha : 0 < a) {u v : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[past B u] A)
    (j : ℕ) (hv : 0 < v) (hj : (j:ℝ) ≤ v) :
    (∫ ω in A, hit a (B (u+v) ω) ∂P) ≤ P.real A * rate a j := by
  let V := fun ω => (A.indicator (fun _ => (1:ℝ)) ω,B u ω)
  let Y := fun ω => B (u+v) ω - B u ω
  let G := fun z : (ℝ × ℝ) × ℝ => z.1.1 * hit a (z.1.2 + z.2)
  have hpast : Measurable[past B u] V :=
    (measurable_const.indicator hA).prodMk (past_eval le_rfl)
  have hV : Measurable V := hpast.mono (past_le hm u) le_rfl
  have hy : Measurable Y := (hm _).sub (hm _)
  have hA' : MeasurableSet A := past_le hm u _ hA
  have hG : Measurable G :=
    measurable_fst.fst.mul ((hit_meas a).comp (measurable_fst.snd.add measurable_snd))
  have hi : IndepFun V Y P := past_indep hB u v hpast
  have he := hi.map_prod_eq_prod_map_map hV.aemeasurable hy.aemeasurable
  have hy' : P.map Y = gaussianReal 0 v := ((hB.shift u).hasLaw_eval v).map_eq
  rw [hy'] at he
  have hcomp : G ∘ (fun ω => (V ω,Y ω)) = A.indicator (fun ω => hit a (B (u+v) ω)) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [Function.comp,G,V,Y,h]
  have hint : Integrable G ((P.map V).prod (gaussianReal 0 v)) := by
    rw [← he,integrable_map_measure hG.aestronglyMeasurable
      (hV.prodMk hy).aemeasurable,hcomp]
    exact (hit_int _ (hm _) _).indicator hA'
  rw [← integral_indicator hA',← hcomp]
  change (∫ ω, G (V ω,Y ω) ∂P) ≤ _
  rw [← integral_map (hV.prodMk hy).aemeasurable hG.aestronglyMeasurable, he,
    integral_prod G hint,integral_map hV.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
  have h₁ : Integrable (fun ω => ∫ y, G (V ω,y) ∂gaussianReal 0 v) P :=
    hint.integral_prod_left.comp_measurable hV
  have h₂ := (integrable_const (μ := P) (rate a j)).indicator hA'
  apply le_trans (integral_mono h₁ h₂ _)
  · rw [integral_indicator hA',setIntegral_const,smul_eq_mul]
  intro ω
  by_cases h : ω ∈ A
  · simpa [G,V,h] using gauss_upper ha (B u ω) j hv hj
  simp [G,V,h]

omit [IsProbabilityMeasure P] in
lemma one_time_lower (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (ha : 0 < a) {c : ℝ} (hc : 0 < c) (hc' : c < 1) (j : ℕ)
    {v : ℝ≥0} (hv : (1+a)^2/(2*(1-c)) < (v:ℝ)) (hj : (v:ℝ) ≤ (j:ℝ)+1) :
    c*rate a (j+1) ≤ ∫ ω, hit a (B v ω) ∂P := by
  rw [← integral_map (hm v).aemeasurable (hit_meas a).aestronglyMeasurable,
    (hB.hasLaw_eval v).map_eq]
  exact gauss_lower ha hc hc' j hv hj

end

section

noncomputable abbrev blockTime (k : ℕ) := (volume : Measure ℝ).restrict (Ioc k (k+1:ℝ))

lemma block_const (k : ℕ) (x : ℝ) : (∫ _s, x ∂blockTime k) = x := by
  rw [blockTime,setIntegral_const,Real.volume_real_Ioc]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {a : ℝ}

lemma hit_block_int (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ) (k : ℕ) :
    Integrable (Function.uncurry (fun s : ℝ => fun ω => hit a (B s.toNNReal ω)))
      ((blockTime k).prod μ) :=
  hit_int _ (sample_meas hm hc) _

lemma int_step (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ) (k : ℕ) :
    (∫ ω, elapsed B a (k+1) ω - elapsed B a k ω ∂μ) =
      ∫ s, ∫ ω, hit a (B s.toNNReal ω) ∂μ ∂blockTime k := by
  rw [integral_integral_swap (hit_block_int μ hm hc a k)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [elapsed_add hc a (show (k:ℝ≥0) ≤ k+1 by simp)]
  simp only [blockTime,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma step_upper (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a) {m : ℕ}
    {A : Set Ω} (hA : MeasurableSet[past B m] A) (j : ℕ) :
    (∫ ω in A, elapsed B a ((m+j:ℕ)+1) ω - elapsed B a (m+j:ℕ) ω ∂P) ≤
      P.real A * rate a j := by
  rw [int_step _ hm hc]
  apply le_trans (integral_mono_ae (hit_block_int (P.restrict A) hm hc a _).integral_prod_left
    (integrable_const (P.real A * rate a j)) _)
  · rw [block_const]
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := ((m+j:ℕ):ℝ)) (b := ((m+j:ℕ):ℝ)+1))] with t ht
  have ht' : (m:ℝ) + j < t := by exact_mod_cast ht.1
  let v := (t-m).toNNReal
  have he : (v:ℝ) = t-m :=
    Real.coe_toNNReal _ (by linarith [show (0:ℝ) ≤ j by positivity])
  have hv : 0 < (v:ℝ) := by linarith [show (0:ℝ) ≤ j by positivity]
  have ht₁ : t.toNNReal = m+v := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by linarith [show (0:ℝ) ≤ m+j by positivity]),
      NNReal.coe_add,NNReal.coe_natCast,he]
    ring
  simp only [Function.uncurry,ht₁]
  exact one_time_upper hB hm ha hA j hv (by linarith)

lemma step_lower (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a)
    {c : ℝ} (hp : 0 < c) (hp' : c < 1) (j : ℕ)
    (hj : (1+a)^2/(2*(1-c)) ≤ (j:ℝ)) :
    c*rate a (j+1) ≤ ∫ ω, elapsed B a (j+1) ω - elapsed B a j ω ∂P := by
  rw [int_step _ hm hc]
  apply le_trans _ (integral_mono_ae (integrable_const (c*rate a (j+1)))
    (hit_block_int P hm hc a _).integral_prod_left _)
  · rw [block_const]
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := (j:ℝ)) (b := (j:ℝ)+1))] with t ht
  have he := Real.coe_toNNReal t ((show (0:ℝ) ≤ j by positivity).trans ht.1.le)
  exact one_time_lower hB hm ha hp hp' j (by rw [he]; exact hj.trans_lt ht.1)
    (by rw [he]; exact ht.2)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a h : ℝ}

lemma elapsed_int (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (a : ℝ) (u : ℝ≥0) :
    Integrable (elapsed B a u) P := occ_integrable P hm hc u measurableSet_Ioo

lemma future_bound (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a)
    {m n : ℕ} (hmn : m ≤ n) {A : Set Ω} (hA : MeasurableSet[past B m] A) :
    (∫ ω in A, elapsed B a n ω - elapsed B a m ω ∂P) ≤ P.real A * totalRate a n := by
  have H (j : ℕ) :
      (∫ ω in A, elapsed B a (m+j:ℕ) ω ∂P) - (∫ ω in A, elapsed B a m ω ∂P)
        ≤ P.real A * totalRate a j := by
    induction j with
    | zero => simp [totalRate]
    | succ j ih =>
      have h₁ := step_upper hB hm hc ha hA j
      rw [integral_sub (elapsed_int P hm hc a _).integrableOn
        (elapsed_int P hm hc a _).integrableOn] at h₁
      rw [Nat.add_succ,Nat.cast_succ,totalRate,Finset.sum_range_succ]
      unfold totalRate at ih
      linarith
  have hj := H (n-m)
  rw [Nat.add_sub_of_le hmn] at hj
  rw [integral_sub (elapsed_int P hm hc a _).integrableOn
    (elapsed_int P hm hc a _).integrableOn]
  exact hj.trans (mul_le_mul_of_nonneg_left
    (totalRate_mono ha (Nat.sub_le n m)) measureReal_nonneg)

lemma mean_lower (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a)
    {c : ℝ} (hp : 0 < c) (hp' : c < 1) :
    ∃ R : ℝ, ∀ n : ℕ, c*totalRate a n - R ≤ ∫ ω, elapsed B a n ω ∂P := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((1+a)^2/(2*(1-c)))
  let R := c * totalRate a (K+1)
  have H : ∀ n : ℕ, c*totalRate a (n+1) - R ≤ ∫ ω, elapsed B a n ω ∂P := by
    intro n
    induction n with
    | zero =>
      apply le_trans _ (integral_nonneg (fun ω => occ_nonneg B (Ioo 1 (1+a)) (0:ℕ) ω))
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (totalRate_mono ha (by omega)) hp.le)
    | succ j ih =>
      by_cases hj : K ≤ j
      · have h₁ := step_lower hB hm hc ha hp hp' j (hK.le.trans (Nat.cast_le.mpr hj))
        rw [integral_sub (elapsed_int P hm hc a _) (elapsed_int P hm hc a _)] at h₁
        rw [Nat.cast_succ,totalRate,Finset.sum_range_succ]
        unfold totalRate at ih
        linarith
      apply le_trans _ (integral_nonneg (fun ω => occ_nonneg B (Ioo 1 (1+a)) (j+1:ℕ) ω))
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (totalRate_mono ha (by omega)) hp.le)
  refine ⟨R,fun n => le_trans ?_ (H n)⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (totalRate_mono ha (Nat.le_succ n)) hp.le) le_rfl

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a h : ℝ}

noncomputable def crossed (B : ℝ≥0 → Ω → ℝ) (a h : ℝ) (u : ℝ≥0) :=
  {ω | h < elapsed B a u ω}

omit [MeasurableSpace Ω] in
lemma crossed_mono (hc : ∀ ω, Continuous (fun t => B t ω)) (a h : ℝ) :
    Monotone (crossed B a h) := by
  intro s t hst ω hω
  exact lt_of_lt_of_le hω (elapsed_mono hc a hst ω)

omit [MeasurableSpace Ω] in
lemma crossed_past (hc : ∀ ω, Continuous (fun t => B t ω)) (a h : ℝ)
    {s u : ℝ≥0} (hs : s ≤ u) : MeasurableSet[past B u] (crossed B a h s) :=
  measurableSet_lt measurable_const (elapsed_past hc a hs)

lemma mean_upper (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a) (hh : 0 < h) (n : ℕ) :
    (∫ ω, elapsed B a n ω ∂P) ≤ h+1 + P.real (crossed B a h n) * totalRate a n := by
  let A := fun k : ℕ => crossed B a h k
  let f := fun ω => elapsed B a n ω - (h+1)
  have hi : Integrable f P := (elapsed_int P hm hc a _).sub (integrable_const _)
  have hA (k : ℕ) : MeasurableSet (A k) :=
    past_le hm k _ (crossed_past hc a h le_rfl)
  have H (k : ℕ) (hk : k ≤ n) :
      (∫ ω in A k, f ω ∂P) ≤ P.real (A k) * totalRate a n := by
    induction k with
    | zero =>
      have he : A 0 = ∅ := by
        ext ω
        simp [A,crossed,elapsed_zero,hh.not_gt]
      simp [he]
    | succ k ih =>
      let E := A (k+1) \ A k
      have hmE : MeasurableSet E := (hA _).diff (hA _)
      have hpE : MeasurableSet[past B (k+1:ℕ)] E :=
        (crossed_past hc a h le_rfl).diff
          (crossed_past hc a h (Nat.cast_le.mpr (Nat.le_succ k)))
      have hstep : (∫ ω in E, f ω ∂P) ≤ P.real E * totalRate a n := by
        apply le_trans _ (future_bound hB hm hc ha hk hpE)
        apply setIntegral_mono_on hi.integrableOn
          ((elapsed_int P hm hc a _).sub (elapsed_int P hm hc a _)).integrableOn hmE
        intro ω hω
        have h₀ : elapsed B a k ω ≤ h := le_of_not_gt hω.2
        have h₁ := elapsed_step hc a k ω
        change elapsed B a n ω - (h+1) ≤ elapsed B a n ω - elapsed B a (k+1:ℕ) ω
        rw [Nat.cast_succ]
        linarith
      have he : A k ∪ E = A (k+1) := union_sdiff_cancel
        (crossed_mono hc a h (Nat.cast_le.mpr (Nat.le_succ k)))
      have hd : Disjoint (A k) E := disjoint_sdiff_self_right
      rw [← he,setIntegral_union hd hmE hi.integrableOn hi.integrableOn,
        measureReal_union hd hmE,add_mul]
      exact add_le_add (ih (by omega)) hstep
  have hneg : (∫ ω in (A n)ᶜ, f ω ∂P) ≤ 0 := by
    apply setIntegral_nonpos (hA n).compl
    intro ω hω
    have h₀ : elapsed B a n ω ≤ h := le_of_not_gt hω
    unfold f
    linarith
  have hsum := add_le_add (H n le_rfl) hneg
  rw [integral_add_compl (hA n) hi, add_zero] at hsum
  unfold f A at hsum
  rw [integral_sub (elapsed_int P hm hc a _) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hsum
  linarith

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a h : ℝ}

lemma total_unbounded (ha : 0 < a) (R : ℝ) : ∃ n : ℕ, R < totalRate a n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (R * √(2*π)/a))
  have hp := lt_of_le_of_lt (le_max_left _ _) hN
  have hr := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨N^2+1,?_⟩
  rw [totalRate,Finset.sum_range_succ']
  have h₁ : (∑ _j ∈ Finset.range (N^2), a/(√(2*π)*N)) ≤
      ∑ j ∈ Finset.range (N^2), rate a (j+1) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [rate, if_neg (Nat.succ_ne_zero _),← div_eq_mul_inv]
    have h₂ : ((j+1:ℕ):ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast Finset.mem_range.mp hj
    rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul (by positivity)]
    gcongr
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow] at h₁
  apply lt_of_lt_of_le _ (h₁.trans (le_add_of_nonneg_right (rate_nonneg ha 0)))
  field_simp at hr ⊢
  linarith

lemma large_time (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ha : 0 < a) (hh : 0 < h) :
    Tendsto (fun T : ℝ≥0 => P.real (crossed B a h T)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc₀,hc₁⟩ := exists_between (show max 0 b < 1 from max_lt one_pos hb)
    have hcp := (le_max_left _ _).trans_lt hc₀
    have hbc := (le_max_right _ _).trans_lt hc₀
    obtain ⟨R,hR⟩ := mean_lower hB hm hc ha hcp hc₁
    obtain ⟨n,hn⟩ := total_unbounded ha ((h+1+R)/(c-b))
    rw [div_lt_iff₀ (sub_pos.mpr hbc)] at hn
    have hn' : b < P.real (crossed B a h n) := by
      by_contra! hcontra
      have hq : 0 ≤ totalRate a n := Finset.sum_nonneg fun _ _ => rate_nonneg ha _
      have hu := mean_upper hB hm hc ha hh n
      linarith only [hR n,hn,hu,mul_le_mul_of_nonneg_right hcontra hq]
    filter_upwards [eventually_ge_atTop (n:ℝ≥0)] with t ht
    exact hn'.trans_le (measureReal_mono (crossed_mono hc a h ht))
  intro b hb
  exact Eventually.of_forall fun _ => measureReal_le_one.trans_lt hb

end

end OMA.S_mo_417846

open OMA.S_mo_417846

theorem OMA.solution : type_of% @OMA.S_mo_417846.main := by
  constructor
  · intro d T L C D M ε h hd _ hL hC hD hM hε hh
    exact uniform_occupation d T L C D M ε h hd hL hC hD hM hε hh
  intro Ω mΩ P pP B hB hm hc a h ha hh
  exact large_time hB hm hc ha hh

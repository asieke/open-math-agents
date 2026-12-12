import OMAStatements.S_mo_282060

/-!
# A positive rule for the negative axis, with a uniform relative bound

Source https://mathoverflow.net/questions/282060 (eyeballfrog)

The Gamma integral suggested in the answer to the question is the
starting point, with the positive parameter as Gamma shape. Our method
of evaluating it uses a panelwise change of variable and beta moments.
Instead of expanding near the singular limit u = ∞, interpolate the
square root between its two endpoint values. Powers and the Jacobian
then have nonnegative coefficients in y, except for the explicit
factor (1−y)^k from the right-end Taylor expansion. The tail is paid
for by the whole integral after a dilation, independently of u.

First we prove the estimate for a fully expanded binomial formula.
Then we eliminate the nested sums by propagating a row of integrals
against the unnormalized Bernstein basis. Multiplying the integrand
by a quadratic takes only three entries for each new entry.
-/

namespace PositiveGauss
open Finset MeasureTheory Real OMA.S_mo_282060
noncomputable section

def binomial (n : ℕ) (a b : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), b^i * a^(n-i) * n.choose i * v i

def moment (r ℓ k : ℕ) (j a d s : ℝ) : ℝ :=
  2/s * binomial r j (1/s) fun i =>
    binomial i (2*a) d fun q =>
      binomial (2*ℓ+2) a d fun v =>
        binomial k 1 (d/s) fun w => betaMoment (i+q+v+w) k

def panel (r ℓ p j : ℕ) (u : ℝ) : ℝ :=
  let a := √(1+u*j)
  let s := a + √(1+u*(j+1))
  let d := u/s
  exp (-(j+1:ℝ)) * ∑ k ∈ range (p+3), moment r ℓ k j a d s / k.factorial

def rule (r ℓ p : ℕ) (u : ℝ) : ℝ :=
  (∑ j ∈ range (2*(r+ℓ+p+3)), panel r ℓ p j u) / r.factorial


theorem beta_real (i k : ℕ) :
    betaMoment i k = ∫ y : ℝ in 0..1, y^i * (1-y)^k := by
  have he := Complex.betaIntegral_eq_Gamma_mul_div ((i:ℂ)+1) ((k:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [show (i:ℂ)+1+(k+1) = ((i+k+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    Complex.betaIntegral] at he
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,betaMoment]
  simp only [add_sub_cancel_right,Complex.cpow_natCast] at he
  simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_one] using he.symm

theorem integrate_bin (n : ℕ) (a b : ℝ) (v : ℕ → ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, v i = ∫ y : ℝ in 0..1, (f y)^i * g y) :
    binomial n a b v = ∫ y : ℝ in 0..1, (a+b*f y)^n * g y := by
  unfold binomial
  simp_rw [h,← intervalIntegral.integral_const_mul]
  have ht : ∀ i ∈ range (n+1), IntervalIntegrable
      (fun y => b^i * a^(n-i) * n.choose i * (f y ^ i * g y)) volume 0 1 :=
    fun i _ => (by fun_prop : Continuous (fun y => b^i * a^(n-i) * n.choose i * (f y ^ i * g y)))
      |>.intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum ht]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp
  rw [add_comm a,add_pow,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

theorem integrated (r ℓ k : ℕ) (j a d s : ℝ) :
    moment r ℓ k j a d s = 2 / s * ∫ y : ℝ in 0..1,
      (j + 1/s*(y*(2*a+d*y)))^r * ((a+d*y)^(2*ℓ+2) *
        ((1+d/s*y)^k * (1-y)^k)) := by
  rw [moment]
  congr 1
  apply integrate_bin r j (1/s) _ (fun y => y*(2*a+d*y))
    (fun y => (a+d*y)^(2*ℓ+2)*((1+d/s*y)^k*(1-y)^k)) (by fun_prop) (by fun_prop)
  intro i
  rw [integrate_bin i (2*a) d _ (fun y => y)
    (fun y => y^i*((a+d*y)^(2*ℓ+2)*((1+d/s*y)^k*(1-y)^k))) (by fun_prop) (by fun_prop)]
  · apply intervalIntegral.integral_congr
    intro y _
    dsimp
    rw [mul_pow]
    ring
  intro q
  rw [integrate_bin (2*ℓ+2) a d _ (fun y => y)
    (fun y => y^(i+q)*((1+d/s*y)^k*(1-y)^k)) (by fun_prop) (by fun_prop)]
  · apply intervalIntegral.integral_congr
    intro y _
    dsimp
    rw [pow_add y]
    ring
  intro v
  rw [integrate_bin k 1 (d/s) _ (fun y => y)
    (fun y => y^(i+q+v)*(1-y)^k) (by fun_prop) (by fun_prop)]
  · apply intervalIntegral.integral_congr
    intro y _
    dsimp
    rw [pow_add y (i+q)]
    ring
  intro w
  rw [beta_real]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp
  rw [pow_add y (i+q+v)]
  ring

end

/-! ## Straightening the square root on a unit interval -/

noncomputable section

variable {u j a s d : ℝ}

def X (j a d s y : ℝ) := j + 1/s*(y*(2*a+d*y))

theorem derivative (j a d s y : ℝ) :
    HasDerivAt (X j a d s) (2/s*(a+d*y)) y := by
  have h := (((hasDerivAt_id' y).mul (((hasDerivAt_id' y).const_mul d).const_add
    (2*a))).const_mul (1/s)).const_add j
  rw [show 2/s*(a+d*y) = 1/s*(1*(2*a+d*y)+y*(d*1)) by ring]
  exact h

theorem factor_right (hs : 0 < s) (he : 2*a+d = s) (j y : ℝ) :
    j+1-X j a d s y = (1+d/s*y)*(1-y) := by
  unfold X
  field_simp
  linear_combination -y * he

theorem interpolate (ha : a^2 = 1+u*j) (hp : 0 < a) (hd : 0 ≤ d) (he : d = u/s)
    {y : ℝ} (hy : 0 ≤ y) :
    √(1+u*X j a d s y) = a+d*y := by
  have ht : 1+u*X j a d s y = (a+d*y)^2 := by
    unfold X
    linear_combination -ha - (y*(2*a+d*y))*he
  rw [ht,Real.sqrt_sq (by positivity)]

theorem integrate_moment {j a d s u : ℝ} (r ℓ k : ℕ) (ha : a^2 = 1+u*j)
    (hp : 0 < a) (hs : 0 < s) (hd : 0 ≤ d) (he : d = u/s) (hv : 2*a+d = s) :
    moment r ℓ k j a d s =
      ∫ x in j..j+1, weight r ℓ u x * (j+1-x)^k := by
  have h0 : X j a d s 0 = j := by simp [X]
  have h1 : X j a d s 1 = j+1 := by
    simp only [X,mul_one,one_mul,hv,one_div,inv_mul_cancel₀ hs.ne']
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := X j a d s) (f' := fun y => 2/s*(a+d*y))
    (g := fun x => weight r ℓ u x * (j+1-x)^k) (fun y _ => derivative ..)
    (by fun_prop) (by unfold weight; fun_prop)
  rw [h0,h1] at h
  rw [integrated,← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
  simp only [Function.comp_apply,weight,interpolate ha hp hd he hy.1,factor_right hs hv]
  unfold X
  rw [mul_pow,show 2*ℓ+2 = (2*ℓ+1)+1 by omega,pow_succ _ (2*ℓ+1)]
  ring

theorem panel_moment (r ℓ k : ℕ) (hj : 0 ≤ j) (hu : 0 ≤ u) :
    let a := √(1+u*j)
    let s := a + √(1+u*(j+1))
    moment r ℓ k j a (u/s) s = ∫ x in j..j+1, weight r ℓ u x * (j+1-x)^k := by
  let a := √(1+u*j)
  let b := √(1+u*(j+1))
  have ha : a^2 = 1+u*j := Real.sq_sqrt (by positivity)
  have hb : b^2 = 1+u*(j+1) := Real.sq_sqrt (by positivity)
  have ht : 0 < a := by unfold a; positivity
  have hs : 0 < a+b := by unfold b; positivity
  apply integrate_moment r ℓ k ha ht hs (div_nonneg hu hs.le) rfl
  field_simp
  linarith

end

/-! ## Taylor bounds with positive coefficients -/

noncomputable section

variable {x u : ℝ}

def polyExp (p : ℕ) (x : ℝ) := ∑ k ∈ range (p+3), x^k / k.factorial

theorem factorial_bound (p : ℕ) : (2:ℝ)^(p+2) ≤ (p+3).factorial := by
  induction p with
  | zero => norm_num [Nat.factorial]
  | succ p ih =>
    rw [show p.succ+3 = (p+3)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
      show p.succ+2 = (p+2)+1 by omega,pow_succ,mul_comm]
    exact mul_le_mul (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) p]) ih
      (by positivity) (by positivity)

theorem taylor (p : ℕ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ polyExp p x ∧ polyExp p x ≤ exp x ∧
      exp x - polyExp p x ≤ exp x / 2^(p+1) := by
  refine ⟨sum_nonneg fun _ _ => by positivity,Real.sum_le_exp_of_nonneg hx _,?_⟩
  let n := p+3
  have hn : 0 < n := by unfold n; omega
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 0 < (n.factorial:ℝ) := by positivity
  calc
    _ ≤ x^n*((n:ℝ)+1)/(n.factorial*(n:ℝ)) := by
      unfold polyExp
      have h := Real.exp_bound' hx hy hn
      unfold n at *
      linarith
    _ ≤ 2 / (n.factorial:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hv]
      have hl : x^n*((n:ℝ)+1) ≤ 2*n := by
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hx hy)
          (show (0:ℝ) ≤ n+1 by positivity)]
      linarith [mul_le_mul_of_nonneg_right hl hv.le]
    _ ≤ 1 / 2^(p+1) := by
      rw [div_le_div_iff₀ hv (by positivity),one_mul,← pow_succ']
      exact factorial_bound p
    _ ≤ _ := div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr hx) (by positivity)

def kernel (r ℓ : ℕ) (u x : ℝ) := exp (-x) * weight r ℓ u x
def approx (r ℓ p j : ℕ) (u x : ℝ) :=
  exp (-(j+1:ℝ)) * (weight r ℓ u x * polyExp p (j+1-x))

theorem kernel_nn (r ℓ : ℕ) (u : ℝ) (hx : 0 ≤ x) : 0 ≤ kernel r ℓ u x := by
  unfold kernel weight
  positivity

theorem kernel_cont (r ℓ : ℕ) (u : ℝ) : Continuous (kernel r ℓ u) := by
  unfold kernel weight
  fun_prop

theorem approx_cont (r ℓ p j : ℕ) (u : ℝ) : Continuous (approx r ℓ p j u) := by
  unfold approx weight polyExp
  fun_prop

theorem sandwich (r ℓ p j : ℕ) (u : ℝ) (hx : x ∈ Set.Icc (j:ℝ) (j+1)) :
    0 ≤ approx r ℓ p j u x ∧ approx r ℓ p j u x ≤ kernel r ℓ u x ∧
    kernel r ℓ u x ≤ approx r ℓ p j u x + kernel r ℓ u x / 2^(p+1) := by
  obtain ⟨ha,hb⟩ := hx
  have hx' := (Nat.cast_nonneg j).trans ha
  obtain ⟨h₁,h₂,h₃⟩ := taylor p (show 0 ≤ (j:ℝ)+1-x by linarith) (by linarith)
  have he : exp (-x) = exp (-(j+1:ℝ)) * exp (j+1-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hw : 0 ≤ exp (-(j+1:ℝ)) * weight r ℓ u x := by unfold weight; positivity
  unfold approx kernel
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_nonneg hw h₁
  · linarith [mul_le_mul_of_nonneg_left h₂ hw]
  · rw [div_eq_mul_inv] at h₃ ⊢
    linarith [mul_le_mul_of_nonneg_left h₃ hw]

theorem panel_as_integral (r ℓ p j : ℕ) (hu : 0 ≤ u) :
    panel r ℓ p j u = ∫ x in (j:ℝ)..j+1, approx r ℓ p j u x := by
  let g (k : ℕ) (x : ℝ) := weight r ℓ u x * (j+1-x)^k / k.factorial
  have hg (k : ℕ) : Continuous (g k) := by unfold g weight; fun_prop
  have he : approx r ℓ p j u = fun x =>
      exp (-(j+1:ℝ)) * ∑ k ∈ range (p+3), g k x := by
    funext x
    simp only [approx,polyExp,mul_sum,g,mul_div_assoc]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun i _ => (hg i).intervalIntegrable _ _)]
  unfold panel
  dsimp only
  congr 1
  apply sum_congr rfl
  intro k _
  rw [panel_moment r ℓ k (Nat.cast_nonneg j) hu]
  exact (intervalIntegral.integral_div _ _).symm

end

/-! ## Integrability and normalization -/

noncomputable section
variable {x u : ℝ}

theorem gamma_converges (r : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x^r) (Set.Ioi 0) volume := by
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using
    Real.GammaIntegral_convergent (show 0 < (r:ℝ)+1 by positivity)

theorem majorant (r ℓ : ℕ) (u : ℝ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x^r * (1+u*x)^ℓ) (Set.Ioi 0) volume := by
  induction ℓ generalizing r with
  | zero => simpa using gamma_converges r
  | succ ℓ ih =>
    have h := (ih r).add ((ih (r+1)).integrable.const_mul u)
    have he : (fun x : ℝ => exp (-x) * x^r * (1+u*x)^ℓ) +
        (fun x : ℝ => u*(exp (-x)*x^(r+1)*(1+u*x)^ℓ)) =
        (fun x : ℝ => exp (-x) * x^r * (1+u*x)^(ℓ+1)) := by
      funext t
      simp only [Pi.add_apply,pow_succ]
      ring
    rw [he] at h
    exact h

theorem weight_eq (r ℓ : ℕ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    weight r ℓ u x = x^r * (1+u*x)^ℓ * √(1+u*x) := by
  rw [weight,pow_succ,pow_mul,Real.sq_sqrt (by positivity),mul_assoc]

theorem converges (r ℓ : ℕ) (hu : 0 ≤ u) :
    IntegrableOn (kernel r ℓ u) (Set.Ioi 0) volume := by
  apply (majorant r (ℓ+1) u).integrable.mono' (kernel_cont r ℓ u).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have ho : 1 ≤ 1+u*t := le_add_of_nonneg_right (mul_nonneg hu ht')
  have hs : √(1+u*t) ≤ 1+u*t := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  rw [Real.norm_of_nonneg (kernel_nn r ℓ u ht'),kernel,weight_eq r ℓ hu ht',pow_succ,
    ← mul_assoc,← mul_assoc,← mul_assoc]
  gcongr

def integral (r ℓ : ℕ) (u : ℝ) := ∫ t in Set.Ioi (0:ℝ), kernel r ℓ u t

theorem lower_gamma (r ℓ : ℕ) (hu : 0 ≤ u) :
    (r.factorial:ℝ) ≤ integral r ℓ u := by
  have hg := Real.Gamma_eq_integral (show 0 < (r:ℝ)+1 by positivity)
  simp only [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,Real.rpow_natCast] at hg
  rw [hg,integral]
  apply setIntegral_mono_on (gamma_converges r) (converges r ℓ hu) measurableSet_Ioi
  intro t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have hs := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg hu ht') :
    1 ≤ 1+u*t)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hs)) (Real.exp_pos _).le

theorem lower_one (r ℓ : ℕ) (hu : 0 ≤ u) : 1 ≤ exactValue r ℓ u := by
  apply (one_le_div (by positivity : (0:ℝ) < r.factorial)).mpr
  exact lower_gamma r ℓ hu

theorem weight_dilate (r ℓ : ℕ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    weight r ℓ u (2*x) ≤ 2^(r+ℓ+1) * weight r ℓ u x := by
  have he : 1+u*(2*x) ≤ 2*(1+u*x) := by linarith
  have hs : √(1+u*(2*x)) ≤ 2*√(1+u*x) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg hu hx]
  rw [weight_eq r ℓ hu hx,weight_eq r ℓ hu (by positivity : 0 ≤ 2*x)]
  calc
    _ ≤ (2*x)^r * (2*(1+u*x))^ℓ * (2*√(1+u*x)) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,pow_succ,pow_add]; ring

theorem exp_dilate (p r ℓ : ℕ) (hx : ((r+ℓ+p+3:ℕ):ℝ) ≤ x) :
    exp (-(2*x)) * 2^(r+ℓ+1) ≤ exp (-x) / 2^(p+2) := by
  have h : (2:ℝ)^(r+ℓ+p+3) ≤ exp x := by
    calc
      _ ≤ exp 1 ^ (r+ℓ+p+3) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ ≤ exp x := by rw [← Real.exp_nat_mul,mul_one]; exact Real.exp_le_exp.mpr hx
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show r+ℓ+1+(p+2)=r+ℓ+p+3 by omega]
  apply le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← Real.exp_add,show -(2*x)+x = -x by ring]

theorem dilation (p r ℓ : ℕ) (hu : 0 ≤ u) (hx : ((r+ℓ+p+3:ℕ):ℝ) ≤ x) :
    kernel r ℓ u (2*x) ≤ kernel r ℓ u x / 2^(p+2) := by
  have ht : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hw : 0 ≤ weight r ℓ u x := by unfold weight; positivity
  unfold kernel
  calc
    _ ≤ exp (-(2*x)) * (2^(r+ℓ+1)*weight r ℓ u x) :=
      mul_le_mul_of_nonneg_left (weight_dilate r ℓ hu ht) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (exp_dilate p r ℓ hx) hw

end

/-! ## A relative tail bound by dilation -/

noncomputable section
variable {u T : ℝ}

theorem piece_le (r ℓ : ℕ) (hu : 0 ≤ u) {s : Set ℝ} (h : s ⊆ Set.Ioi 0) :
    (∫ x in s, kernel r ℓ u x) ≤ integral r ℓ u := by
  apply setIntegral_mono_set (converges r ℓ hu) _ (Filter.Eventually.of_forall fun _ => @h _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact kernel_nn r ℓ u (le_of_lt ht)

theorem tail_bound (r ℓ p : ℕ) (hu : 0 ≤ u) :
    (∫ x in Set.Ioi ((2*(r+ℓ+p+3):ℕ):ℝ), kernel r ℓ u x) ≤
      integral r ℓ u / 2^(p+1) := by
  let a := ((r+ℓ+p+3:ℕ):ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : Set.Ioi a ⊆ Set.Ioi (0:ℝ) := Set.Ioi_subset_Ioi ha
  have hf := (converges r ℓ hu).mono_set hs
  have hg : IntegrableOn (fun x => kernel r ℓ u x / 2^(p+2)) (Set.Ioi a) volume :=
    hf.integrable.div_const _
  have hi : IntegrableOn (fun x => kernel r ℓ u (2*x)) (Set.Ioi a) volume := by
    have hc : Continuous (fun x : ℝ => kernel r ℓ u (2*x)) :=
      (kernel_cont r ℓ u).comp (continuous_const.mul continuous_id)
    apply hg.integrable.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hv : 0 ≤ x := ha.trans (le_of_lt hx)
    rw [Real.norm_of_nonneg (kernel_nn r ℓ u (by positivity : 0 ≤ 2*x))]
    exact dilation p r ℓ hu (le_of_lt hx)
  have he := setIntegral_mono_on hi hg measurableSet_Ioi
    (fun _ h => dilation p r ℓ hu (le_of_lt h))
  rw [integral_comp_mul_left_Ioi _ _ (by norm_num : (0:ℝ) < 2),smul_eq_mul,integral_div] at he
  have ht := he.trans (div_le_div_of_nonneg_right (piece_le r ℓ hu hs) (by positivity))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change (∫ x in Set.Ioi (2*a), kernel r ℓ u x) ≤ _
  rw [show 2^(p+2) = (2:ℝ)^(p+1)*2 by ring] at ht
  rw [show integral r ℓ u / (2^(p+1)*2) = integral r ℓ u / 2^(p+1) / 2 by ring] at ht
  linarith

theorem split_at (r ℓ : ℕ) (hu : 0 ≤ u) (ht : 0 ≤ T) :
    integral r ℓ u = (∫ t in 0..T, kernel r ℓ u t) +
      ∫ t in Set.Ioi T, kernel r ℓ u t := by
  have hg := converges r ℓ hu
  rw [intervalIntegral.integral_of_le ht,← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hg.mono_set Set.Ioc_subset_Ioi_self)
      (hg.mono_set (Set.Ioi_subset_Ioi ht)),Set.Ioc_union_Ioi_eq_Ioi ht]
  rfl

def partialValue (r ℓ n : ℕ) (u : ℝ) := ∫ x in 0..(n:ℝ), kernel r ℓ u x
def finiteRule (r ℓ p n : ℕ) (u : ℝ) := ∑ j ∈ range n, panel r ℓ p j u

theorem panel_bounds (r ℓ p j : ℕ) (hu : 0 ≤ u) :
    let y := ∫ x in (j:ℝ)..j+1, kernel r ℓ u x
    0 ≤ panel r ℓ p j u ∧ panel r ℓ p j u ≤ y ∧ y ≤ panel r ℓ p j u + y / 2^(p+1) := by
  have hf := (kernel_cont r ℓ u).intervalIntegrable (μ := volume) (j:ℝ) (j+1)
  have hg := (approx_cont r ℓ p j u).intervalIntegrable (μ := volume) (j:ℝ) (j+1)
  have h : (j:ℝ) ≤ j+1 := by linarith
  dsimp only
  rw [panel_as_integral r ℓ p j hu]
  refine ⟨intervalIntegral.integral_nonneg h (fun _ ht => (sandwich r ℓ p j u ht).1),
    intervalIntegral.integral_mono_on h hg hf (fun _ ht => (sandwich r ℓ p j u ht).2.1),?_⟩
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_add hg (hf.div_const _)]
  exact intervalIntegral.integral_mono_on h hf (hg.add (hf.div_const _))
    (fun _ ht => (sandwich r ℓ p j u ht).2.2)

theorem first_part (r ℓ p n : ℕ) (hu : 0 ≤ u) :
    0 ≤ finiteRule r ℓ p n u ∧ finiteRule r ℓ p n u ≤ partialValue r ℓ n u ∧
    partialValue r ℓ n u ≤ finiteRule r ℓ p n u + partialValue r ℓ n u / 2^(p+1) := by
  have he : partialValue r ℓ n u =
      ∑ j ∈ range n, ∫ x in (j:ℝ)..j+1, kernel r ℓ u x := by
    simpa [partialValue] using (intervalIntegral.sum_integral_adjacent_intervals
      (n := n) (a := fun j : ℕ => (j:ℝ)) (μ := volume)
        (fun i _ => (kernel_cont r ℓ u).intervalIntegrable _ _)).symm
  rw [he,finiteRule,sum_div,← sum_add_distrib]
  exact ⟨sum_nonneg fun j _ => (panel_bounds r ℓ p j hu).1,
    sum_le_sum fun j _ => (panel_bounds r ℓ p j hu).2.1,
    sum_le_sum fun j _ => (panel_bounds r ℓ p j hu).2.2⟩

end

/-! ## Propagation of the beta integrals -/

noncomputable section

def basis (n i : ℕ) (y : ℝ) := y^i * (1-y)^(n-i)
def quad (a b c y : ℝ) := a*(1-y)^2 + b*y*(1-y) + c*y^2
def Rep (f : ℝ → ℝ) (n : ℕ) (v : Row) : Prop :=
  v.size = n+1 ∧ Continuous f ∧ ∀ i ≤ n,
    readAt v i = ∫ y in (0:ℝ)..1, basis n i y * f y

theorem start (n : ℕ) : Rep (fun _ => 1) n (seed n) := by
  refine ⟨by simp [seed],continuous_const,?_⟩
  intro i hi
  simp only [readAt,seed,Array.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le hi),
    Option.getD_some,beta_real,basis,mul_one]

variable {f : ℝ → ℝ} {n : ℕ} {v : Row}

theorem update_one (h : Rep f (n+2) v) (a b c : ℝ) :
    Rep (fun y => quad a b c y * f y) n (step a b c v) := by
  obtain ⟨hs,hf,hm⟩ := h
  refine ⟨by simp [step,hs],by unfold quad; fun_prop,?_⟩
  intro i hi
  have he : readAt (step a b c v) i =
      a*readAt v i + b*readAt v (i+1) + c*readAt v (i+2) := by
    simp only [readAt,step,Array.getElem?_ofFn,dif_pos (show i < v.size - 2 by omega),
      Option.getD_some]
  have hg (q : ℕ) : IntervalIntegrable (fun y => basis (n+2) q y * f y) volume 0 1 :=
    (show Continuous (fun y => basis (n+2) q y * f y) by unfold basis; fun_prop).intervalIntegrable ..
  rw [he,hm i (by omega),hm (i+1) (by omega),hm (i+2) (by omega),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_const_mul c,
    ← intervalIntegral.integral_add ((hg i).const_mul a) ((hg (i+1)).const_mul b),
    ← intervalIntegral.integral_add (((hg i).const_mul a).add ((hg (i+1)).const_mul b))
      ((hg (i+2)).const_mul c)]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [basis,quad,show n+2-i = n-i+2 by omega,show n+2-(i+1) = n-i+1 by omega,
    show n+2-(i+2) = n-i by omega,pow_add]
  ring

theorem update_many (k n : ℕ) (h : Rep f (n+2*k) v) (a b c : ℝ) :
    Rep (fun y => quad a b c y ^ k * f y) n ((step a b c)^[k] v) := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [show n+2*k.succ = n+2+2*k by omega] at h
    have he := update_one (ih (n+2) h) a b c
    rw [Function.iterate_succ_apply']
    simpa only [pow_succ',mul_assoc] using he

theorem read_value (h : Rep f n v) : value v = ∫ y in (0:ℝ)..1, f y := by
  obtain ⟨hs,hf,hm⟩ := h
  unfold value
  rw [hs,Nat.add_sub_cancel]
  let g (i : ℕ) (y : ℝ) := (n.choose i:ℝ)*(basis n i y * f y)
  have hg (i : ℕ) : Continuous (g i) := by unfold g basis; fun_prop
  calc
    _ = ∑ i ∈ range (n+1), ∫ y in (0:ℝ)..1, g i y := by
      apply sum_congr rfl
      intro i hi
      rw [hm i (by simpa using hi),← intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum (fun i _ => (hg i).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro y _
      have he : (∑ i ∈ range (n+1), g i y) = (y+(1-y))^n * f y := by
        rw [add_pow,sum_mul]
        apply sum_congr rfl
        intro i _
        unfold g basis
        ring
      simpa using he

end

/-! ## Equivalence of the two formulas and the error estimate -/

noncomputable section
variable {f : ℝ → ℝ} {v : Row}

theorem collect_eq (d : ℝ) (m k : ℕ) (h : Rep f (2*m) v) :
    collect d m k v = ∑ i ∈ range m,
      (∫ y in (0:ℝ)..1, quad 1 (1+d) 0 y ^ i * f y)/(k+i).factorial := by
  induction m generalizing k v f with
  | zero => simp [collect]
  | succ m ih =>
    rw [show 2*m.succ = 2*m+2 by omega] at h
    rw [collect,read_value h,ih (k+1) (update_one h 1 (1+d) 0),sum_range_succ',add_comm]
    simp only [pow_zero,one_mul,Nat.add_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [show k+1+i=k+(i+1) by omega,pow_succ,mul_assoc]

theorem quad_x (j a d s y : ℝ) :
    quad j (2*j + 2*a/s) (j+(2*a+d)/s) y = j + 1/s*(y*(2*a+d*y)) := by
  unfold quad
  ring

theorem quad_a (a d y : ℝ) : quad (a^2) (2*a*(a+d)) ((a+d)^2) y = (a+d*y)^2 := by
  unfold quad
  ring

theorem quad_d (d y : ℝ) : quad 1 (1+d) 0 y = (1+d*y)*(1-y) := by
  unfold quad
  ring

theorem fast_eq (r ℓ p j : ℕ) (u : ℝ) : fastPanel r ℓ p j u = panel r ℓ p j u := by
  let a := √(1+u*j)
  let s := a+√(1+u*(j+1))
  let d := u/s
  let n := p+3
  let m := ℓ+1
  have hs := start (2*n + 2*m + 2*r)
  have h₁ := update_many r (2*n + 2*m) hs j (2*j+2*a/s) (j+(2*a+d)/s)
  have h₂ := update_many m (2*n) h₁ (a^2) (2*a*(a+d)) ((a+d)^2)
  unfold fastPanel panel
  dsimp only
  rw [collect_eq (d/s) n 0 h₂,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.zero_add,integrated,← mul_div_assoc]
  congr 2
  apply intervalIntegral.integral_congr
  intro y _
  simp only [quad_x,quad_a,quad_d,← pow_mul,mul_pow,m,d,s,a]
  rw [show 2*(ℓ+1)=2*ℓ+2 by omega]
  ring

theorem fast_rule_eq (r ℓ p : ℕ) (u : ℝ) : fastRule r ℓ p u = rule r ℓ p u := by
  simp only [fastRule,rule,fast_eq]

theorem accuracy (r ℓ p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ rule r ℓ p u ∧
    0 ≤ exactValue r ℓ u - rule r ℓ p u ∧
    exactValue r ℓ u - rule r ℓ p u ≤ exactValue r ℓ u / 2^p := by
  let n := 2*(r+ℓ+p+3)
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hs : partialValue r ℓ n u ≤ integral r ℓ u := by
    rw [partialValue,intervalIntegral.integral_of_le hn]
    exact piece_le r ℓ hu Set.Ioc_subset_Ioi_self
  have he := split_at r ℓ hu hn
  have ht := tail_bound r ℓ p hu
  obtain ⟨h₁,h₂,h₃⟩ := first_part r ℓ p n hu
  have hd : integral r ℓ u - finiteRule r ℓ p n u ≤ integral r ℓ u / 2^p := by
    have hm := div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^(p+1))
    have hi : integral r ℓ u / 2^p =
        integral r ℓ u / 2^(p+1) + integral r ℓ u / 2^(p+1) := by
      rw [pow_succ]
      ring
    rw [hi]
    unfold partialValue n at *
    linarith
  have hp : 0 < (r.factorial:ℝ) := by positivity
  change 0 ≤ finiteRule r ℓ p n u / r.factorial ∧
    0 ≤ integral r ℓ u / r.factorial - finiteRule r ℓ p n u / r.factorial ∧
    integral r ℓ u / r.factorial - finiteRule r ℓ p n u / r.factorial ≤
      integral r ℓ u / r.factorial / 2^p
  rw [← sub_div,div_right_comm (integral r ℓ u)]
  exact ⟨div_nonneg h₁ hp.le,div_nonneg (sub_nonneg.mpr (h₂.trans hs)) hp.le,
    div_le_div_of_nonneg_right hd hp.le⟩

end
end PositiveGauss

open PositiveGauss OMA.S_mo_282060 in
theorem OMA.solution : type_of% @OMA.S_mo_282060.main := by
  intro r ℓ p u hu
  rw [fast_rule_eq]
  exact ⟨converges r ℓ hu,lower_one r ℓ hu,accuracy r ℓ p hu⟩

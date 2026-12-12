import OMAStatements.S_mo_308112
import Mathlib

/-!
# Skewness distinguishes the lag of a Brownian integral

MathOverflow 308112, https://mathoverflow.net/questions/308112
Proof by @asieke with GPT-6.3 Astra.

Dormire specified an affine change in a comment. The answer is negative.
For each a in [1/2,1) the integral has mean zero, variance a(1−a) and
third moment (1−a)²(4a−1). The square of the standardized third moment
is t(3−t)² with t=(1−a)/a. This increases strictly in t on (0,1].
Consequently no two distinct such lags can be related even by an affine
map with negative slope. We do not compute the optional CDF.

Mateusz Kwaśnicki (https://mathoverflow.net/a/342554) considered a
quadratic form in Gaussian increments and discussed numerical evidence
from its spectrum. We work directly with the whole left sum, bypassing
spectral limits. In changing variables in the lagged term one must
keep the shift in the integrator, in contrast to the proposed formula
of rjm (https://mathoverflow.net/a/309547).

## Argument

* For a grid with m steps of length h set Xᵢ=B(ih+a)−B(ih) and
  Yᵢ=B(ih+a+h)−B(ih+a). The summand Xᵢ Yᵢ is a martingale difference.
  Compute with the Gaussian increments directly. The third moment
  contains only the terms 3 E[Xᵢ Yᵢ Xⱼ² Yⱼ²] for i<j.
* When mh ≤ a, Xⱼ contains Yᵢ. Its portion before Yᵢ overlaps Xᵢ by
  a−(j−i)h, and the portion after Yᵢ is a fresh centered increment.
  Thus the summand before multiplication by 3 is 2h²(a−(j−i)h).
  Summation gives the exact cubic polynomial in approx_cube.
* To justify taking moments at the limit for the actual integral,
  bound the L⁴ norm of the change under dyadic subdivision by a
  geometric sequence. Each new midpoint gives a correction of the
  form (difference of two half increments) times a fresh half
  increment. A conditional fourth moment estimate summed by induction
  suffices. The L⁴ limit exists for every 0<a<1 and is unique up to
  almost sure equality even when only convergence in probability is
  specified. Hölder continuity of the integrated fourfold product
  passes the first three moments to the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}

def E (P : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ∂P
def AllMom (P : Measure Ω) (X : Ω → ℝ) := ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp X q P
variable [IsProbabilityMeasure P]

theorem AllMom.int (h : AllMom P X) : Integrable X P := (h 1 (by simp)).integrable le_rfl

omit [IsProbabilityMeasure P] in
theorem AllMom.add (hx : AllMom P X) (hy : AllMom P Y) : AllMom P (X+Y) :=
  fun q h => (hx q h).add (hy q h)

omit [IsProbabilityMeasure P] in
theorem AllMom.sub (hx : AllMom P X) (hy : AllMom P Y) : AllMom P (X-Y) :=
  fun q h => (hx q h).sub (hy q h)

omit [IsProbabilityMeasure P] in
theorem AllMom.mul (hx : AllMom P X) (hy : AllMom P Y) : AllMom P (X*Y) := by
  intro q h
  have ht : 2*q ≠ ∞ := ENNReal.mul_ne_top (by norm_num) h
  have : (2*q).HolderTriple (2*q) q := by
    constructor
    rw [← two_mul, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)]
  exact (hy _ ht).mul (hx _ ht)

theorem mom_const (c : ℝ) : AllMom P (fun _ => c) := fun _ _ => memLp_const _

theorem AllMom.smul (hx : AllMom P X) (c : ℝ) : AllMom P (c • X) :=
  (mom_const c).mul hx

theorem mom_zero : AllMom P (0 : Ω → ℝ) := mom_const _

theorem AllMom.pow (hx : AllMom P X) (m : ℕ) : AllMom P (X^m) := by
  induction m with
  | zero => rw [pow_zero];exact mom_const _
  | succ m ih => rw [pow_succ];exact ih.mul hx

omit [IsProbabilityMeasure P] in
theorem mom_sum {α : Type*} (S : Finset α) {F : α → Ω → ℝ}
    (h : ∀ i ∈ S, AllMom P (F i)) : AllMom P (∑ i ∈ S, F i) := by
  intro q hq
  simpa only [← Finset.sum_apply] using memLp_finsetSum S (fun i hi => h i hi q hq)

theorem E_add (hx : AllMom P X) (hy : AllMom P Y) :
    E P (X+Y) = E P X + E P Y := integral_add hx.int hy.int
theorem E_sub (hx : AllMom P X) (hy : AllMom P Y) :
    E P (X-Y) = E P X - E P Y := integral_sub hx.int hy.int
theorem E_smul (P : Measure Ω) (c : ℝ) (X : Ω → ℝ) :
    E P (c • X) = c * E P X := integral_const_mul c X
@[simp] theorem E_zero (P : Measure Ω) : E P (0 : Ω → ℝ) = 0 := by simp [E]
@[simp] theorem E_const (c : ℝ) : E P (fun _ => c) = c := by simp [E]
theorem E_sum {α : Type*} (S : Finset α) {F : α → Ω → ℝ}
    (h : ∀ i ∈ S, AllMom P (F i)) : E P (∑ i ∈ S, F i) = ∑ i ∈ S, E P (F i) := by
  simp only [E,Finset.sum_apply]
  exact integral_finsetSum _ (fun i hi => (h i hi).int)

variable {B : ℝ≥0 → Ω → ℝ} {s t u : ℝ≥0}

def Past (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (X : Ω → ℝ) :=
  ∃ g : (Set.Iic t → ℝ) → ℝ, Measurable g ∧ X = fun ω => g fun s => B s ω

omit [MeasurableSpace Ω] in
section
theorem past_var (B : ℝ≥0 → Ω → ℝ) (h : s ≤ t) : Past B t (B s) :=
  ⟨_,measurable_pi_apply (⟨s,h⟩ : Set.Iic t),rfl⟩

theorem Past.sub (hx : Past B t X) (hy : Past B t Y) : Past B t (X-Y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨_,hf.sub hg,rfl⟩

theorem Past.mul (hx : Past B t X) (hy : Past B t Y) : Past B t (X*Y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨_,hf.mul hg,rfl⟩

theorem Past.pow (hx : Past B t X) (m : ℕ) : Past B t (X^m) := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨_,hf.pow_const m,rfl⟩

theorem past_sum {α : Type*} (S : Finset α) {F : α → Ω → ℝ}
    (h : ∀ i ∈ S, Past B t (F i)) : Past B t (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨_,measurable_const (a:=(0:ℝ)),rfl⟩
  | @insert i S hi ih =>
    rw [sum_insert hi]
    obtain ⟨f,hf,h₁⟩ := h i (mem_insert_self ..)
    obtain ⟨g,hg,h₂⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [h₁,h₂]
    exact ⟨_,hf.add hg,rfl⟩

end
omit [IsProbabilityMeasure P] in
theorem Past.indep (hx : Past B t X) (hb : IsPreBrownianReal B P) (h : ℝ≥0) :
    IndepFun X (B (t+h) - B t) P := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact (hb.indepFun_shift t).symm.comp hf (measurable_pi_apply h)

omit [IsProbabilityMeasure P] in
theorem mom_B (h : IsPreBrownianReal B P) (s : ℝ≥0) : AllMom P (B s) :=
  fun _ hq => (h.isGaussianProcess.hasGaussianLaw_eval s).memLp hq

end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
variable {B : ℝ≥0 → Ω → ℝ} {s t u : ℝ≥0}

def D (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) := B (s+t) - B s

theorem mom_D (hb : IsPreBrownianReal B P) (s t : ℝ≥0) : AllMom P (D B s t) :=
  (mom_B hb _).sub (mom_B hb _)

omit [MeasurableSpace Ω] in
theorem past_D (B : ℝ≥0 → Ω → ℝ) (h : s+t ≤ u) : Past B u (D B s t) :=
  (past_var B h).sub (past_var B (le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ t)) h))

theorem mean_D (hb : IsPreBrownianReal B P) (s t : ℝ≥0) : E P (D B s t) = 0 :=
  (hb.shift s).integral_eval t

theorem sq_B (hb : IsPreBrownianReal B P) (s : ℝ≥0) : E P (B s ^ 2) = s := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have h := hb.covariance_eval s s
  rw [covariance_eq_sub (mom_B hb _ 2 (by norm_num)) (mom_B hb _ 2 (by norm_num)),
    hb.integral_eval,zero_mul,sub_zero,min_self] at h
  rw [sq]; exact h

theorem sq_D (hb : IsPreBrownianReal B P) (s t : ℝ≥0) : E P (D B s t ^ 2) = t :=
  sq_B (hb.shift s) t

theorem cube_D (hb : IsPreBrownianReal B P) (s t : ℝ≥0) : E P (D B s t ^ 3) = 0 := by
  have hi := ((hb.shift s).neg.hasLaw_eval t).identDistrib ((hb.shift s).hasLaw_eval t)
  have h : E P ((-D B s t)^3) = E P (D B s t^3) :=
    (hi.comp (show Measurable (fun x : ℝ => x^3) by fun_prop)).integral_eq
  rw [show (-D B s t)^3 = -(D B s t^3) by ring] at h
  unfold E at *
  simp only [Pi.neg_apply,integral_neg] at h
  linarith

def κ : ℝ := |∫ x : ℝ, x^4 ∂gaussianReal 0 1|+1
theorem κ_pos : 0 < κ := by unfold κ; positivity
theorem fourth_D (hb : IsPreBrownianReal B P) (s t : ℝ≥0) :
    E P (D B s t ^ 4) ≤ κ * (t:ℝ)^2 := by
  by_cases h : t = 0
  · simp [h,D]
  have he := (((hb.shift s).smul h).hasLaw_eval 1).integral_comp
    (show AEStronglyMeasurable (fun x : ℝ => x^4) (gaussianReal 0 1) by fun_prop)
  have hp : 0 < (t:ℝ) := by positivity
  have hr : (Real.sqrt (t:ℝ))^4 = (t:ℝ)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]
  simp only [Function.comp_def,mul_one,mul_pow,inv_pow,hr,integral_const_mul] at he
  change ((t:ℝ)^2)⁻¹ * E P (D B s t ^ 4) = _ at he
  rw [mul_comm,← div_eq_mul_inv,div_eq_iff (by positivity)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem factor (hb : IsPreBrownianReal B P) (hx : AllMom P X) (hp : Past B s X) (t : ℝ≥0) :
    E P (X*D B s t) = 0 := by
  have h : E P (X*D B s t) = E P X * E P (D B s t) :=
    (hp.indep hb t).integral_mul_eq_mul_integral
      (hx 2 (by norm_num)).1 ((mom_D hb s t) 2 (by norm_num)).1
  rw [h,mean_D hb,mul_zero]

theorem factor_pow (hb : IsPreBrownianReal B P) (hx : AllMom P X) (hp : Past B s X)
    (t : ℝ≥0) (k : ℕ) : E P (X*D B s t^k) = E P X * E P (D B s t^k) := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hi : IndepFun X (D B s t ^ k) P :=
    (hp.indep hb t).comp measurable_id (show Measurable (fun y : ℝ => y^k) by fun_prop)
  exact hi.integral_mul_eq_mul_integral (hx 2 (by norm_num)).1
    ((mom_D hb s t).pow k 2 (by norm_num)).1

end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
variable {B : ℝ≥0 → Ω → ℝ} {s t u : ℝ≥0}

/-- Products with a single fresh Gaussian factor have zero mean. -/
theorem add_sq (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y) (t : ℝ≥0) :
    E P ((X+Y*D B s t)^2) = E P (X^2) + E P (Y^2)*t := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hd := mom_D hb s t
  rw [show (X+Y*D B s t)^2 = X^2 + (2:ℝ) • (X*Y*D B s t) + Y^2*(D B s t)^2 by
        ext; simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    E_add ((hx.pow 2).add (((hx.mul hy).mul hd).smul _)) ((hy.pow 2).mul (hd.pow 2)),
    E_add (hx.pow 2) (((hx.mul hy).mul hd).smul _), E_smul,factor hb (hx.mul hy) (px.mul py),
    factor_pow hb (hy.pow 2) (py.pow 2),sq_D hb,mul_zero,add_zero]

theorem add_cube (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y) (t : ℝ≥0) :
    E P ((X+Y*D B s t)^3) = E P (X^3) + 3 * E P (X*Y^2)*t := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hd := mom_D hb s t
  have h₁ := ((((hx.pow 2).mul hy).mul hd).smul 3)
  have h₂ := (((hx.mul (hy.pow 2)).mul (hd.pow 2)).smul 3)
  have h₃ := (hy.pow 3).mul (hd.pow 3)
  rw [show (X+Y*D B s t)^3 = X^3 + (3:ℝ) • (X^2*Y*D B s t) +
        (3:ℝ) • (X*Y^2*(D B s t)^2) + Y^3*(D B s t)^3 by
        ext; simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    E_add (((hx.pow 3).add h₁).add h₂) h₃,E_add ((hx.pow 3).add h₁) h₂,E_add (hx.pow 3) h₁,
    E_smul,E_smul,factor hb ((hx.pow 2).mul hy) ((px.pow 2).mul py),
    factor_pow hb (hx.mul (hy.pow 2)) (px.mul (py.pow 2)),sq_D hb,
    factor_pow hb (hy.pow 3) (py.pow 3),cube_D hb]
  ring

theorem add_fourth (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y) (t : ℝ≥0) :
    E P ((X+Y*D B s t)^4) = E P (X^4) + 6 * E P (X^2*Y^2)*t +
      E P (Y^4) * E P (D B s t ^ 4) := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hd := mom_D hb s t
  have h₁ := (((hx.pow 3).mul hy).mul hd).smul 4
  have h₂ := (((hx.pow 2).mul (hy.pow 2)).mul (hd.pow 2)).smul 6
  have h₃ := ((hx.mul (hy.pow 3)).mul (hd.pow 3)).smul 4
  have h₄ := (hy.pow 4).mul (hd.pow 4)
  rw [show (X+Y*D B s t)^4 = X^4 + (4:ℝ) • (X^3*Y*D B s t) +
        (6:ℝ) • (X^2*Y^2*(D B s t)^2) + (4:ℝ) • (X*Y^3*(D B s t)^3) +
        Y^4*(D B s t)^4 by
        ext; simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    E_add ((((hx.pow 4).add h₁).add h₂).add h₃) h₄,
    E_add (((hx.pow 4).add h₁).add h₂) h₃,E_add ((hx.pow 4).add h₁) h₂,E_add (hx.pow 4) h₁,
    E_smul,E_smul,E_smul,factor hb ((hx.pow 3).mul hy) ((px.pow 3).mul py),
    factor_pow hb ((hx.pow 2).mul (hy.pow 2)) ((px.pow 2).mul (py.pow 2)),sq_D hb,
    factor_pow hb (hx.mul (hy.pow 3)) (px.mul (py.pow 3)),cube_D hb,
    factor_pow hb (hy.pow 4) (py.pow 4)]
  ring

theorem add_tail (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y) (t : ℝ≥0) :
    E P (X*(Y+D B s t)^2) = E P (X*Y^2) + E P X * t := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hd := mom_D hb s t
  have h₁ := ((hx.mul hy).mul hd).smul 2
  rw [show X*(Y+D B s t)^2 = X*Y^2 + (2:ℝ) • (X*Y*D B s t) + X*(D B s t)^2 by
        ext; simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    E_add ((hx.mul (hy.pow 2)).add h₁) (hx.mul (hd.pow 2)),E_add (hx.mul (hy.pow 2)) h₁,
    E_smul,factor hb (hx.mul hy) (px.mul py),factor_pow hb hx px,sq_D hb,mul_zero,add_zero]

theorem crossing (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y) (t : ℝ≥0) :
    E P (X*D B s t*(Y+D B s t)^2) = 2 * E P (X*Y)*t := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hd := mom_D hb s t
  have h₁ := (hx.mul (hy.pow 2)).mul hd
  have h₂ := ((hx.mul hy).mul (hd.pow 2)).smul 2
  rw [show X*D B s t*(Y+D B s t)^2 = X*Y^2*D B s t + (2:ℝ) • (X*Y*(D B s t)^2) +
        X*(D B s t)^3 by
        ext; simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    E_add (h₁.add h₂) (hx.mul (hd.pow 3)),E_add h₁ h₂,E_smul,
    factor hb (hx.mul (hy.pow 2)) (px.mul (py.pow 2)),
    factor_pow hb (hx.mul hy) (px.mul py),sq_D hb,factor_pow hb hx px,cube_D hb]
  ring
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a h u v : ℝ≥0} {i j m : ℕ}

theorem overlap (hb : IsPreBrownianReal B P) (hu : u ≤ v) (hv : v ≤ u+a) :
    E P (D B u a * (B (u+a) - B v)) = ↑(u+a) - (v:ℝ) := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have H (s t : ℝ≥0) : E P (B s * B t) = ↑(min s t) := by
    have g := hb.covariance_eval s t
    rw [covariance_eq_sub (mom_B hb _ 2 (by norm_num)) (mom_B hb _ 2 (by norm_num)),
      hb.integral_eval,zero_mul,sub_zero] at g
    exact g
  have H' (s : ℝ≥0) : E P (D B u a * B s) =
      ↑(min (u+a) s) - (↑(min u s):ℝ) := by
    rw [D,sub_mul,E_sub ((mom_B hb _).mul (mom_B hb _)) ((mom_B hb _).mul (mom_B hb _)),H,H]
  rw [mul_sub,E_sub ((mom_D hb _ _).mul (mom_B hb _))
    ((mom_D hb _ _).mul (mom_B hb _)),H',H',min_self,
    min_eq_left (hu.trans hv),min_eq_right hv,min_eq_left hu]
  ring

def step (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (i : ℕ) :=
  D B (i*h) a * D B (i*h+a) h
def approx (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :=
  ∑ i ∈ range m, step B a h i

theorem step_mom (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (i : ℕ) :
    AllMom P (step B a h i) := (mom_D hb _ _).mul (mom_D hb _ _)

theorem approx_mom (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (m : ℕ) :
    AllMom P (approx B a h m) :=
  mom_sum (range m) (fun i _ => step_mom hb a h i)

omit [MeasurableSpace Ω] in
theorem past_approx (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :
    Past B (m*h+a) (approx B a h m) := by
  apply past_sum
  intro i hi
  have hi' : ((i:ℝ≥0)+1) ≤ m := by exact_mod_cast mem_range.mp hi
  have hu : (i:ℝ≥0)*h+a+h ≤ m*h+a := by
    rw [add_right_comm,← add_one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hi' (by positivity)) _
  exact (past_D _ (le_trans (le_add_of_nonneg_right (by positivity)) hu)).mul (past_D _ hu)

theorem step_center (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (i : ℕ) :
    E P (step B a h i) = 0 := factor hb (mom_D hb _ _) (past_D B le_rfl) h

theorem approx_center (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (m : ℕ) :
    E P (approx B a h m) = 0 := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  unfold approx
  rw [E_sum _ (fun _ _ => step_mom hb a h _)]
  exact sum_eq_zero fun _ _ => step_center hb _ _ _

omit [MeasurableSpace Ω] in
theorem approx_inc (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :
    approx B a h (m+1) = approx B a h m + step B a h m := by
  exact sum_range_succ _ _

theorem approx_sq (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (m : ℕ) :
    E P (approx B a h m ^ 2) = (m:ℝ)*a*h := by
  induction m with
  | zero => simp [approx]
  | succ m ih =>
    rw [approx_inc, step,add_sq hb (approx_mom hb a h m) (past_approx _ _ _ _)
      (mom_D hb _ _) (past_D B le_rfl),ih,sq_D hb]
    push_cast; ring

theorem mixed (hb : IsPreBrownianReal B P) (hi : i < j) (hj : (j:ℝ≥0)*h ≤ a) :
    E P (step B a h i * D B (j*h) a ^ 2) =
      2 * ((i:ℝ)*h+a-j*h) * h := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  let r := (i:ℝ≥0)*h+a
  let w := (j:ℝ≥0)*h
  have hi' : ((i:ℝ≥0)+1) ≤ j := by exact_mod_cast hi
  have hv : w ≤ r := hj.trans (le_add_of_nonneg_left (by positivity))
  have hu : (i:ℝ≥0)*h ≤ w := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi.le) (by positivity)
  have horder : r+h ≤ w+a := by
    unfold r w
    rw [add_right_comm,← add_one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hi' (by positivity)) _
  have he : D B w a = (B (r+h)-B w) + D B (r+h) (w+a-(r+h)) := by
    rw [D,D,add_tsub_cancel_of_le horder]
    abel
  have h₁ := add_tail hb (step_mom hb a h i)
    ((past_D B (show (i:ℝ≥0)*h+a ≤ r+h from le_add_of_nonneg_right (by positivity))).mul
      (past_D B le_rfl))
    ((mom_B hb (r+h)).sub (mom_B hb w))
    ((past_var B le_rfl).sub (past_var B (hv.trans (le_add_of_nonneg_right (by positivity)))))
    (w+a-(r+h))
  rw [step_center hb,zero_mul,add_zero] at h₁
  rw [he,h₁,show B (r+h)-B w = (B r - B w) + D B r h by rw [D];abel]
  rw [step,crossing hb (mom_D hb _ _) (past_D B le_rfl)
     ((mom_B hb r).sub (mom_B hb w)) ((past_var B le_rfl).sub (past_var B hv)),
     overlap hb hu hv]
  simp [w]
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a h : ℝ≥0} {i j m : ℕ}

theorem sum_id (m : ℕ) : (∑ i ∈ range m, (i:ℝ)) = m*(m-1:ℝ)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast;ring

theorem cross_sum (hb : IsPreBrownianReal B P) (hj : (j:ℝ≥0)*h ≤ a) :
    E P (approx B a h j * D B (j*h) a ^ 2) =
      2*h*(j*a - (j:ℝ)*(j+1)*h/2) := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  rw [approx,Finset.sum_mul,E_sum _ (fun i _ => (step_mom hb a h i).mul ((mom_D hb _ _).pow 2))]
  rw [sum_congr rfl (g:=fun i : ℕ => 2*((i:ℝ)*h+a-j*h)*h) (fun i hi => mixed hb (mem_range.mp hi) hj)]
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,
    sum_id,sum_const,sum_const,card_range]
  simp only [nsmul_eq_mul]
  ring

theorem approx_cube (hb : IsPreBrownianReal B P) (hm : (m:ℝ≥0)*h ≤ a) :
    E P (approx B a h m ^ 3) = 3*m*(m-1:ℝ)*h^2*a - m*(m-1:ℝ)*(m+1)*h^3 := by
  induction m with
  | zero => simp [approx]
  | succ m ih =>
    have h₀ : (m:ℝ≥0)*h ≤ a := le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ m)) (by positivity)) hm
    rw [approx_inc,step,add_cube hb (approx_mom hb a h m) (past_approx _ _ _ _)
      (mom_D hb _ _) (past_D B le_rfl),ih h₀,cross_sum hb h₀]
    push_cast; ring

end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
variable {B : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {u v : ℝ}

theorem mixed_le [IsProbabilityMeasure P] (hx : AllMom P X) (hy : AllMom P Y)
    (hu : 0 < u) (hv : 0 < v) (hx' : E P (X^4) ≤ u^2) (hy' : E P (Y^4) ≤ v^2) :
    E P (X^2*Y^2) ≤ u*v := by
  have h : E P ((2*u*v) • (X^2*Y^2)) ≤ E P ((v^2) • (X^4) + (u^2) • (Y^4)) := by
    apply integral_mono (((hx.pow 2).mul (hy.pow 2)).smul _).int
      ((((hx.pow 4).smul _).add ((hy.pow 4).smul _)).int)
    intro ω
    simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    linarith only [sq_nonneg (v*X ω^2-u*Y ω^2)]
  rw [E_add ((hx.pow 4).smul _) ((hy.pow 4).smul _), E_smul,E_smul,E_smul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*u*v by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hx' (sq_nonneg v),
    mul_le_mul_of_nonneg_left hy' (sq_nonneg u)]

def C : ℝ := κ + 4
theorem C_pos : 0 < C := by unfold C; linarith only [κ_pos]
theorem κ_le : κ ≤ C^2 := by unfold C; nlinarith [κ_pos]
theorem fourth_nn (P : Measure Ω) (X : Ω → ℝ) : 0 ≤ E P (X^4) :=
  integral_nonneg fun ω => show 0 ≤ X ω ^ 4 by positivity

theorem fourth_step (hb : IsPreBrownianReal B P)
    (hx : AllMom P X) (px : Past B s X) (hy : AllMom P Y) (py : Past B s Y)
    (hu : 0 < u) (hv : 0 < v) (hx' : E P (X^4) ≤ u^2) (hy' : E P (Y^4) ≤ v^2) :
    E P ((X+Y*D B s t)^4) ≤ (u+C*v*t)^2 := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have h₀ : (3:ℝ) ≤ C := by unfold C; linarith only [κ_pos]
  rw [add_fourth hb hx px hy py]
  have hm := mixed_le hx hy hu hv hx' hy'
  calc
    _ ≤ u^2 + 6 * (u*v) * t + v^2*(C^2*(t:ℝ)^2) := by
      have ht := (fourth_D hb s t).trans (mul_le_mul_of_nonneg_right κ_le (sq_nonneg _))
      exact add_le_add (add_le_add hx' (by gcongr))
        (mul_le_mul hy' ht (fourth_nn ..) (sq_nonneg _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ u*v*(t:ℝ) by positivity)]

theorem diff_fourth (hb : IsPreBrownianReal B P) (s r t : ℝ≥0) :
    E P ((D B s t - D B r t)^4) ≤ (4*C*(t:ℝ))^2 := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have h : E P ((D B s t - D B r t)^4) ≤
      E P ((8:ℝ) • (D B s t ^ 4 + D B r t ^ 4)) := by
    apply integral_mono (((mom_D hb s t).sub (mom_D hb r t)).pow 4).int
      ((((mom_D hb s t).pow 4).add ((mom_D hb r t).pow 4)).smul 8).int
    intro ω
    simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    generalize D B s t ω = x
    generalize D B r t ω = y
    linarith only [sq_nonneg ((x+y)*(x-y)),sq_nonneg ((x+y)*x),sq_nonneg ((x+y)*y)]
  rw [E_smul,E_add ((mom_D hb s t).pow 4) ((mom_D hb r t).pow 4)] at h
  linarith only [h,fourth_D hb s t,fourth_D hb r t,mul_le_mul_of_nonneg_right κ_le
    (sq_nonneg (t:ℝ))]
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a h : ℝ≥0}

def gap (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (i : ℕ) :=
  (D B (i*(2*h)+a) h - D B (i*(2*h)) h) * D B (i*(2*h)+h+a) h

def extra (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :=
  ∑ i ∈ range m, gap B a h i

omit [MeasurableSpace Ω] in
theorem pair_gap (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :
    step B a h (2*m) + step B a h (2*m+1) - step B a (2*h) m = gap B a h m := by
  unfold step gap D
  push_cast
  ring_nf

omit [MeasurableSpace Ω] in
theorem refine_sum (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :
    approx B a h (2*m) - approx B a (2*h) m = extra B a h m := by
  induction m with
  | zero => simp [approx, extra]
  | succ m ih =>
    rw [Nat.mul_succ, approx_inc, approx_inc, approx_inc,
      show extra B a h (m+1) = extra B a h m + gap B a h m from sum_range_succ _ _,
      ← ih, ← pair_gap]
    abel

theorem extra_mom (hb : IsPreBrownianReal B P) (a h : ℝ≥0) (m : ℕ) :
    AllMom P (extra B a h m) := by
  rw [← refine_sum]
  exact (approx_mom hb _ _ _).sub (approx_mom hb _ _ _)

omit [MeasurableSpace Ω] in
theorem past_extra (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (m : ℕ) :
    Past B (m*(2*h)+h+a) (extra B a h m) := by
  rw [← refine_sum]
  apply Past.sub <;> apply past_sum <;> intro i hi
  · have hi' : (i:ℝ≥0)+1 ≤ 2*m := by exact_mod_cast mem_range.mp hi
    have hu : (i:ℝ≥0)*h+a+h ≤ m*(2*h)+h+a := by
      rw [add_right_comm,← add_one_mul]
      gcongr
      linarith [mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ h)]
    exact (past_D _ (le_trans (le_add_of_nonneg_right (by positivity)) hu)).mul (past_D _ hu)
  · have hi' : (i:ℝ≥0)+1 ≤ m := by exact_mod_cast mem_range.mp hi
    have hu : (i:ℝ≥0)*(2*h)+a+2*h ≤ m*(2*h)+h+a := by
      rw [add_right_comm,← add_one_mul]
      gcongr
      linarith [mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 2*h)]
    exact (past_D _ (le_trans (le_add_of_nonneg_right (by positivity)) hu)).mul (past_D _ hu)

theorem fourth_extra (hb : IsPreBrownianReal B P) (a : ℝ≥0) (hh : 0 < h) (m : ℕ) :
    E P (extra B a h m ^4) ≤ (((m:ℝ)+1)*C*(4*C*(h:ℝ))*h)^2 := by
  induction m with
  | zero => simpa [extra,E] using sq_nonneg ((0+1)*C*(4*C*(h:ℝ))*h)
  | succ m ih =>
    have hc := C_pos
    rw [show extra B a h (m+1) = extra B a h m + gap B a h m from sum_range_succ _ _]
    refine le_trans (fourth_step hb (extra_mom hb _ _ _) (past_extra _ _ _ _)
      ((mom_D hb _ _).sub (mom_D hb _ _))
      ((past_D _ (by rw [add_right_comm])).sub (past_D _ (by simp)))
      (by positivity) (by positivity) ih (diff_fourth hb _ _ _)) ?_
    push_cast
    exact le_of_eq (by ring)
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_308112
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a : ℝ≥0}

omit [MeasurableSpace Ω] in
theorem left_eq (B : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (n : ℕ) :
    left B a n = approx B a (mesh a n) (2^n) := by
  funext ω
  simp only [left,approx,Finset.sum_apply,step,D,Pi.mul_apply,Pi.sub_apply]
  apply sum_congr rfl
  intro i _
  ring_nf

theorem left_mom (hb : IsPreBrownianReal B P) (a : ℝ≥0) (n : ℕ) :
    AllMom P (left B a n) := by
  rw [left_eq]
  exact approx_mom hb _ _ _

theorem mesh_pair (a : ℝ≥0) (n : ℕ) : 2*mesh a (n+1) = mesh a n := by
  unfold mesh
  rw [pow_succ]
  field_simp

theorem mesh_coe (ha : lag a) (n : ℕ) : (mesh a n : ℝ) = (1-(a:ℝ))/2^n := by
  rw [mesh,NNReal.coe_div,NNReal.coe_sub ha.2.le]
  push_cast
  rfl

theorem four_norm {X : Ω → ℝ} (hX : MemLp X 4 P) :
    ‖hX.toLp X‖^4 = E P (X^4) := by
  have eq : (∫ ω, ‖X ω‖ ^ (4:ℝ≥0∞).toReal ∂P) = E P (X^4) := by
    unfold E
    apply integral_congr_ae
    filter_upwards with ω
    norm_num [Real.norm_eq_abs,← Real.rpow_natCast_mul, Even.pow_abs]
  have hp := fourth_nn P X
  rw [Lp.norm_toLp, hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),eq,
      ENNReal.toReal_ofReal (by positivity),← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem numerical_bound (ha : lag a) (n : ℕ) :
    (((↑(2^n:ℕ):ℝ)+1)*C*(4*C*mesh a (n+1))*mesh a (n+1))^2 ≤
      (2*C*(Real.sqrt (1/2))^n)^4 := by
  have hc := C_pos
  have hm : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have ht : (mesh a (n+1) : ℝ) ≤ 1 / (2^n*2) := by
    rw [mesh_coe ha,pow_succ]
    gcongr
    simp
  push_cast
  calc
    _ ≤ ( (2^n+2^n)*C*(4*C*(1/(2^n*2))) * (1/(2^n*2)))^2 := by gcongr
    _ ≤ _ := by
      rw [show 4 = 2*2 from rfl, pow_mul (2*C*_ : ℝ),mul_pow _ ((Real.sqrt _)^n),
        ← pow_mul, Nat.mul_comm n, pow_mul,Real.sq_sqrt (by norm_num),div_pow,one_pow]
      field_simp
      nlinarith [sq_nonneg C, pow_nonneg hc.le 4]

def grid (hb : IsPreBrownianReal B P) (a : ℝ≥0) (n : ℕ) : Lp ℝ 4 P :=
  (left_mom hb a n 4 (by norm_num)).toLp _

theorem grid_ae (hb : IsPreBrownianReal B P) (a : ℝ≥0) (n : ℕ) :
    grid hb a n =ᵐ[P] left B a n :=
  MemLp.coeFn_toLp _

local instance four_fact : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

theorem grid_limit (hb : IsPreBrownianReal B P) (ha : lag a) :
    ∃ J : Lp ℝ 4 P, Tendsto (grid hb a) atTop (𝓝 J) ∧ Ito P B a J := by
  have hc := C_pos
  have h : CauchySeq (grid hb a) := by
    apply cauchySeq_of_le_geometric (Real.sqrt (1/2)) (2*C)
      ((Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num))
    intro n
    rw [dist_comm,dist_eq_norm]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ 0 by decide)).mp
    unfold grid
    rw [← MemLp.toLp_sub,four_norm,left_eq,left_eq,pow_succ' (2:ℕ) n,← mesh_pair a n,refine_sum]
    have hh : 0 < mesh a (n+1) := div_pos (tsub_pos_of_lt ha.2) (by positivity)
    exact (fourth_extra hb a hh _).trans (numerical_bound ha n)
  obtain ⟨J,hJ⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨J,hJ,(Lp.memLp J).aestronglyMeasurable.aemeasurable,
    (tendstoInMeasure_of_tendsto_Lp hJ).congr (grid_ae hb a) (by rfl)⟩
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_308112
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a : ℝ≥0}
local instance four_again : Fact (1 ≤ (4:ℝ≥0∞)) := four_fact

local instance four_two : (4:ℝ≥0∞).HolderTriple 4 2 := by
  constructor
  rw [show (4:ℝ≥0∞) = 2*2 by norm_num,← two_mul, ENNReal.mul_inv (.inl (by norm_num))
    (.inl (by norm_num)), ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)]

def pair4 (P : Measure Ω) := (ContinuousLinearMap.mul ℝ ℝ).holderL P 4 4 2

def moment4 (F G H J : Lp ℝ 4 P) :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing P 2 2 (pair4 P F G) (pair4 P H J)

theorem moment4_eq {F G H J : Lp ℝ 4 P} {X Y Z W : Ω → ℝ}
    (hf : F =ᵐ[P] X) (hg : G =ᵐ[P] Y) (hh : H =ᵐ[P] Z) (hj : J =ᵐ[P] W) :
    moment4 F G H J = E P (X*Y*(Z*W)) := by
  rw [moment4, ContinuousLinearMap.lpPairing_eq_integral,E]
  apply integral_congr_ae
  have hfg : pair4 P F G =ᵐ[P] fun ω => F ω * G ω :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) F G
  have hhj : pair4 P H J =ᵐ[P] fun ω => H ω * J ω :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) H J
  filter_upwards [hfg,hhj,hf,hg,hh,hj] with ω u v p q r s
  simp only [u,v,p,q,r,s,Pi.mul_apply,ContinuousLinearMap.mul_apply']

theorem apply_tends {R S T : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (L : R →L[ℝ] S →L[ℝ] T) {f : ℕ → R} {g : ℕ → S} {x : R} {y : S}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => L (f n) (g n)) atTop (𝓝 (L x y)) :=
  (L.continuous₂.tendsto (x,y)).comp (hf.prodMk_nhds hg)

theorem moment4_cont {f g h j : ℕ → Lp ℝ 4 P} {F G H J : Lp ℝ 4 P}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hh : Tendsto h atTop (𝓝 H)) (hj : Tendsto j atTop (𝓝 J)) :
    Tendsto (fun n => moment4 (f n) (g n) (h n) (j n)) atTop (𝓝 (moment4 F G H J)) := by
  exact apply_tends ((ContinuousLinearMap.mul ℝ ℝ).lpPairing P 2 2)
    (apply_tends (pair4 P) hf hg) (apply_tends (pair4 P) hh hj)

theorem transfer [IsProbabilityMeasure P] {I : Ω → ℝ}
    (hb : IsPreBrownianReal B P) (ha : lag a) (hi : Ito P B a I) :
    MemLp I 4 P ∧
    Tendsto (fun n => E P (left B a n)) atTop (𝓝 (E P I)) ∧
    Tendsto (fun n => E P (left B a n ^ 2)) atTop (𝓝 (E P (I ^ 2))) ∧
    Tendsto (fun n => E P (left B a n ^ 3)) atTop (𝓝 (E P (I ^ 3))) := by
  obtain ⟨J,hJ,hJ'⟩ := grid_limit hb ha
  have hj : J =ᵐ[P] I := tendstoInMeasure_ae_unique hJ'.2 hi.2
  let U := (memLp_const (μ:=P) (p:=4) (1:ℝ)).toLp _
  have hu : U =ᵐ[P] (1 : Ω → ℝ) := MemLp.coeFn_toLp _
  have tu : Tendsto (fun _ : ℕ => U) atTop (𝓝 U) := tendsto_const_nhds
  have h1 := moment4_cont hJ tu tu tu
  have h2 := moment4_cont hJ hJ tu tu
  have h3 := moment4_cont hJ hJ hJ tu
  refine ⟨(Lp.memLp J).ae_eq hj,?_,?_,?_⟩
  · simpa only [fun n => moment4_eq (grid_ae hb a n) hu hu hu,
      moment4_eq hj hu hu hu,mul_one] using h1
  · simpa only [fun n => moment4_eq (grid_ae hb a n) (grid_ae hb a n) hu hu,
      moment4_eq hj hj hu hu,mul_one,pow_two] using h2
  · simpa only [fun n => moment4_eq (grid_ae hb a n) (grid_ae hb a n) (grid_ae hb a n) hu,
      moment4_eq hj hj hj hu,mul_one,pow_succ,pow_zero,one_mul] using h3
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_308112
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a : ℝ≥0} {X : Ω → ℝ}

theorem mesh_total (a : ℝ≥0) (n : ℕ) :
    (↑(2^n:ℕ):ℝ≥0)*mesh a n = 1-a := by
  unfold mesh
  push_cast
  field_simp

theorem mesh_real (ha : lag a) (n : ℕ) :
    (↑(2^n:ℕ):ℝ)*mesh a n = 1-(a:ℝ) := by
  rw [mesh_coe ha]
  push_cast
  field_simp

theorem mesh_small (ha : lag a) : Tendsto (fun n => (mesh a n : ℝ)) atTop (𝓝 0) := by
  simp_rw [mesh_coe ha]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem left_sq (hb : IsPreBrownianReal B P) (ha : lag a) (n : ℕ) :
    E P (left B a n ^ 2) = a*(1-(a:ℝ)) := by
  rw [left_eq,approx_sq hb,← mesh_real ha n]
  ring

theorem left_cube (hb : IsPreBrownianReal B P) (ha : lag a) (ha' : 1 ≤ a+a) (n : ℕ) :
    E P (left B a n ^ 3) = (1-(a:ℝ))*(1-a-mesh a n)*(3*a-(1-a+mesh a n)) := by
  have hm : (↑(2^n:ℕ):ℝ≥0)*mesh a n ≤ a := by
    rw [mesh_total]
    exact tsub_le_iff_right.mpr ha'
  rw [left_eq,approx_cube hb hm,← mesh_real ha n]
  ring

theorem moments [IsProbabilityMeasure P] (hb : IsPreBrownianReal B P)
    (ha : lag a) (ha' : 1 ≤ a+a) (hx : Ito P B a X) :
    Integrable X P ∧ E P X = 0 ∧ E P (X^2) = a*(1-(a:ℝ)) ∧
    E P (X^3) = (1-(a:ℝ))^2*(4*a-1) := by
  obtain ⟨hm,h₁,h₂,h₃⟩ := transfer hb ha hx
  refine ⟨hm.integrable (by norm_num),tendsto_nhds_unique h₁ ?_,
    tendsto_nhds_unique h₂ ?_,tendsto_nhds_unique h₃ ?_⟩
  · simp_rw [left_eq,approx_center hb]
    exact tendsto_const_nhds
  · simp_rw [left_sq hb ha]
    exact tendsto_const_nhds
  · simp_rw [left_cube hb ha ha']
    have ht := mesh_small ha
    rw [show (1-(a:ℝ))^2*(4*a-1) =
      (1-(a:ℝ))*(1-a-0)*(3*a-(1-a+0)) by ring]
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.add ht))
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_308112
open scoped NNReal ENNReal
namespace Delay
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a b : ℝ≥0} {X Y : Ω → ℝ} {u v r s : ℝ}

theorem equal_shift [IsProbabilityMeasure P] (hx : Integrable X P) (hy : Integrable Y P)
    (ex : E P X = 0) (ey : E P Y = 0) (he : same P X Y u v r s) :
    u/v = r/s := by
  have h := IdentDistrib.integral_eq he
  unfold E at ex ey
  rw [integral_div, integral_div, integral_sub hx (integrable_const u),
    integral_sub hy (integrable_const r),ex,ey] at h
  simpa [neg_div] using h

theorem equal_mom (he : same P X Y u v r s) (he' : u/v = r/s) (k : ℕ) :
    E P (X^k) / v^k = E P (Y^k) / s^k := by
  have h := (IdentDistrib.comp he (show Measurable (fun t : ℝ => (t+u/v)^k) by fun_prop)).integral_eq
  have hx (x : ℝ) : ((x-u)/v+u/v)^k = x^k/v^k := by rw [sub_div,sub_add_cancel,div_pow]
  have hy (y : ℝ) : ((y-r)/s+u/v)^k = y^k/s^k := by rw [he',sub_div,sub_add_cancel,div_pow]
  simp only [Function.comp_apply,hx,hy] at h
  rw [integral_div, integral_div] at h
  exact h

def shape (t : ℝ) := t*(3-t)^2
def param (a : ℝ≥0) : ℝ := (1-a)/(a:ℝ)

theorem scaled_shape (ha : lag a) (hv : v ≠ 0) :
    (((1-(a:ℝ))^2*(4*a-1))/v^3)^2 / (((a:ℝ)*(1-a))/v^2)^3 = shape (param a) := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha.1
  have h' : 0 < 1-(a:ℝ) := sub_pos.mpr (by exact_mod_cast ha.2)
  unfold shape param
  field_simp
  ring

theorem shape_strict {x y : ℝ} (h : x < y) (hy : y ≤ 1) : shape x < shape y := by
  have hx : 0 < 1-x := by linarith
  have hy' : 0 ≤ 1-y := by linarith
  have eq : shape y - shape x =
      (y-x)*(3*(1-x)+3*(1-y)+(1-x)^2+(1-x)*(1-y)+(1-y)^2) := by
    unfold shape; ring
  have : 0 < y-x := by linarith
  apply sub_pos.mp
  rw [eq]
  positivity

theorem param_le (ha : lag a) (ha' : 1 ≤ a+a) : param a ≤ 1 := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha.1
  have h' : 1 ≤ (a:ℝ)+a := by exact_mod_cast ha'
  exact (div_le_iff₀ h).mpr (by linarith)

theorem distinguish [IsProbabilityMeasure P] (hb : IsPreBrownianReal B P)
    (ha : lag a) (ha' : 1 ≤ a+a) (hc : lag b) (hc' : 1 ≤ b+b)
    (hx : Ito P B a X) (hy : Ito P B b Y) (hv : v ≠ 0) (hs : s ≠ 0)
    (he : same P X Y u v r s) : a = b := by
  obtain ⟨ix,ex,x₂,x₃⟩ := moments hb ha ha' hx
  obtain ⟨iy,ey,y₂,y₃⟩ := moments hb hc hc' hy
  have e := equal_mom he (equal_shift ix iy ex ey he)
  have e₂ := e 2
  have e₃ := e 3
  rw [x₂,y₂] at e₂
  rw [x₃,y₃] at e₃
  have heq : shape (param a) = shape (param b) := by
    rw [← scaled_shape ha hv, ← scaled_shape hc hs, e₂,e₃]
  have heq' : param a = param b := by
    rcases lt_trichotomy (param a) (param b) with h|h|h
    · exact False.elim ((shape_strict h (param_le hc hc')).ne heq)
    · exact h
    · exact False.elim ((shape_strict h (param_le ha ha')).ne heq.symm)
  have hp : (0:ℝ) < a := by exact_mod_cast ha.1
  have hq : (0:ℝ) < b := by exact_mod_cast hc.1
  unfold param at heq'
  rw [div_eq_div_iff hp.ne' hq.ne'] at heq'
  exact NNReal.eq (by linarith)
end
end Delay

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_308112 Delay
open scoped NNReal ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_308112.main := by
  intro Ω _ P _ B hB
  have hb := hB.toIsPreBrownianReal
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨J,_,hj⟩ := grid_limit hb ha
    exact ⟨J,hj⟩
  · intro a X ha ha' hx
    exact (moments hb ha ha' hx).2
  · intro a b X Y ha ha' hc hc' hx hy u v r s hv hs he
    exact distinguish hb ha ha' hc hc' hx hy hv hs he
  · rintro ⟨F,f,g,h,h'⟩
    have ha : lag (1/2) := by norm_num [lag]
    have hc : lag (2/3) := by norm_num [lag]
    obtain ⟨hx,hv⟩ := h _ ha
    obtain ⟨hy,hs⟩ := h _ hc
    have e := distinguish hb ha (by norm_num) hc (by norm_num; rw [le_div_iff₀ (by norm_num)]; norm_num) hx hy hv hs (h' _ _ ha hc)
    norm_num at e

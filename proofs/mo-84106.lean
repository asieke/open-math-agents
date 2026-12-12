import OMAStatements.S_mo_84106
import Mathlib

/-!
# Interpolation from mean oscillation of the highest derivatives

Source: https://mathoverflow.net/questions/84106
Credit: @asieke. Question by Evgeniy Lokharu. Related methods include
Lokharu, Gagliardo–Nirenberg inequality for maximal functions measuring
smoothness (2011), and Nguyen, Do, Trong and Thanh, Generalized
Gagliardo–Nirenberg inequalities via Muramatu’s integral formula (2022).

We correct a single smooth averaging operator T by replacing it with
I − (I − T)^(k+1). Comparing these corrected operators at adjacent scales
uses only derivatives of a difference of two averages. Thus the argument
works directly for mean oscillations, including at the integer endpoint.
-/

open Set Filter Topology MeasureTheory Metric
open scoped BigOperators ContDiff ENNReal MeasureTheory Convolution
open OMA.S_mo_84106

noncomputable section
namespace CorrectedAverage

variable {n k l : ℕ} {f g u v : E n → ℝ} {D : DerivativeData n}
  {x h : E n} {s t b A B C q r α p θ : ℝ}



def bump (n : ℕ) (s : ℝ) (hs : 0 < s) : ContDiffBump (0 : E n) :=
  ⟨s/2, s, half_pos hs, half_lt_self hs⟩

def ker (n : ℕ) (s : ℝ) : E n → ℝ :=
  if hs : 0 < s then (bump n s hs).normed volume else 0

lemma ker_cd (n : ℕ) (s : ℝ) : ContDiff ℝ ∞ (ker n s) := by
  unfold ker
  split
  · exact ContDiffBump.contDiff_normed _
  · exact contDiff_const

lemma ker_cc (n : ℕ) (s : ℝ) : HasCompactSupport (ker n s) := by
  unfold ker
  split
  · exact ContDiffBump.hasCompactSupport_normed _
  · exact HasCompactSupport.zero

lemma ker_nonneg (s : ℝ) (x : E n) : 0 ≤ ker n s x := by
  unfold ker
  split
  · exact ContDiffBump.nonneg_normed _ _
  · exact le_rfl

lemma ker_mass (n : ℕ) (hs : 0 < s) : ∫ z, ker n s z = 1 := by
  rw [ker, dif_pos hs]
  exact ContDiffBump.integral_normed _

lemma ker_support (n : ℕ) (hs : 0 < s) : Function.support (ker n s) = ball 0 s := by
  rw [ker, dif_pos hs, ContDiffBump.support_normed_eq]
  rfl

lemma ker_le (hs : 0 < s) (z : E n) :
    ker n s z ≤ (2:ℝ)^n / volume.real (closedBall (0:E n) s) := by
  rw [ker, dif_pos hs]
  simpa [bump] using (bump n s hs).normed_le_div_measure_closedBall_rOut volume 2
    (by show s ≤ 2*(s/2); linarith) z

lemma ker_int (n : ℕ) (s : ℝ) : Integrable (ker n s) :=
  (ker_cd n s).continuous.integrable_of_hasCompactSupport (ker_cc n s)

/-- Smooth averaging, its error and the corrected averaging operator. -/
def T (s : ℝ) (f : E n → ℝ) := f ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] ker n s
def R (s : ℝ) (f : E n → ℝ) := f - T s f
def P (s : ℝ) (k : ℕ) (f : E n → ℝ) := f - (R s)^[k] f
def Δ (h : E n) (f : E n → ℝ) : E n → ℝ := fun x => f (x+h) - f x

lemma T_apply (s : ℝ) (f : E n → ℝ) (x : E n) :
    T s f x = ∫ y, f y * ker n s (x-y) := convolution_mul

lemma T_swap (s : ℝ) (f : E n → ℝ) (x : E n) :
    T s f x = ∫ y, f (x-y) * ker n s y := convolution_mul_swap

lemma T_cd (hf : LocallyIntegrable f volume) (s : ℝ) : ContDiff ℝ ∞ (T s f) :=
  (ker_cc n s).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf (ker_cd n s)

lemma T_li (hf : LocallyIntegrable f volume) (s : ℝ) : LocallyIntegrable (T s f) volume :=
  (T_cd hf s).continuous.locallyIntegrable

lemma R_li (hf : LocallyIntegrable f volume) (s : ℝ) : LocallyIntegrable (R s f) volume :=
  hf.sub (T_li hf s)

lemma iterR_li (hf : LocallyIntegrable f volume) (s : ℝ) (k : ℕ) :
    LocallyIntegrable ((R s)^[k] f) volume := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact R_li ih s

lemma P_li (hf : LocallyIntegrable f volume) (s : ℝ) (k : ℕ) :
    LocallyIntegrable (P s k f) volume := hf.sub (iterR_li hf s k)

lemma T_int (hf : LocallyIntegrable f volume) (s : ℝ) (x : E n) :
    Integrable (fun y => f y * ker n s (x-y)) :=
  ((ker_cc n s).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf (ker_cd n s).continuous x).integrable

lemma T_int' (hf : LocallyIntegrable f volume) (s : ℝ) (x : E n) :
    Integrable (fun y => f (x-y) * ker n s y) :=
  ((ker_cc n s).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf (ker_cd n s).continuous x).integrable_swap

lemma T_sub (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (s : ℝ) :
    T s (f - g) = T s f - T s g := by
  ext x
  simp only [Pi.sub_apply, T_apply, sub_mul]
  exact integral_sub (T_int hf s x) (T_int hg s x)

lemma R_sub (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (s : ℝ) :
    R s (f - g) = R s f - R s g := by
  unfold R
  rw [T_sub hf hg]
  abel

lemma P_succ (hf : LocallyIntegrable f volume) (s : ℝ) (k : ℕ) :
    P s (k+1) f = T s f + R s (P s k f) := by
  unfold P
  rw [Function.iterate_succ_apply', R_sub hf (iterR_li hf s k)]
  unfold R
  abel

lemma T_assoc (hf : LocallyIntegrable f volume) (s t : ℝ) :
    T t (T s f) = f ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] (ker n s ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] ker n t) := by
  have hn : LocallyIntegrable (fun y => ‖f y‖) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).norm
  have hc := (ker_cc n s).norm.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (ker_cc n t).norm
  have hg := (ker_cc n t).norm.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (ker_cd n s).continuous.norm.locallyIntegrable (ker_cd n t).continuous.norm
  funext x
  exact convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun a b c => mul_assoc a b c)
    hf.aestronglyMeasurable (ker_cd n s).continuous.aestronglyMeasurable
    (ker_cd n t).continuous.aestronglyMeasurable
    (Eventually.of_forall ((ker_cc n s).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf
      (ker_cd n s).continuous))
    (Eventually.of_forall ((ker_cc n t).norm.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (ker_cd n s).continuous.norm.locallyIntegrable (ker_cd n t).continuous.norm))
    (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hn hg x)

lemma T_comm (hf : LocallyIntegrable f volume) (s t : ℝ) : T s (T t f) = T t (T s f) := by
  rw [T_assoc hf, T_assoc hf]
  have h : ker n t ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] ker n s = ker n s ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] ker n t := by
    funext z
    rw [convolution_mul_swap, convolution_mul]
    simp only [mul_comm]
  rw [h]

lemma T_iterR (hf : LocallyIntegrable f volume) (s t : ℝ) (k : ℕ) :
    T t ((R s)^[k] f) = (R s)^[k] (T t f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi := iterR_li hf s k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold R at *
    rw [T_sub hi (T_li hi s), T_comm hi t s, ih]

lemma T_diff (hf : LocallyIntegrable f volume) (s : ℝ) (h : E n) :
    T s (Δ h f) = Δ h (T s f) := by
  funext x
  simp only [Δ, T_swap, add_sub_right_comm, sub_mul]
  simp only [show ∀ y : E n, x - y + h = x + h - y by intro y; abel]
  exact integral_sub (T_int' hf _ _) (T_int' hf _ _)

lemma R_diff (hf : LocallyIntegrable f volume) (s : ℝ) (h : E n) :
    R s (Δ h f) = Δ h (R s f) := by
  unfold R
  rw [T_diff hf]
  funext x
  simp only [Δ, Pi.sub_apply]
  ring

lemma T_const (n : ℕ) (hs : 0 < s) (a : ℝ) : T s (fun _ : E n => a) = fun _ => a := by
  funext x
  rw [T_swap, integral_const_mul, ker_mass _ hs, mul_one]

lemma T_bound_local (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (hb : ∀ z ∈ ball x s, |f z| ≤ C) : |T s f x| ≤ C := by
  rw [T_swap, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y : E n, C * ker n s y := by
      apply integral_mono (T_int' hf _ _).norm ((ker_int n s).const_mul C)
      intro y
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ker_nonneg _ _)]
      by_cases h : ker n s y = 0
      · simp [h]
      · have hy : y ∈ Function.support (ker n s) := h
        rw [ker_support n hs, mem_ball_zero_iff] at hy
        exact mul_le_mul_of_nonneg_right (hb (x-y) (by simpa [mem_ball, dist_eq_norm] using hy))
          (ker_nonneg _ _)
    _ = C := by rw [integral_const_mul, ker_mass n hs, mul_one]

lemma R_bound_local (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (hb : ∀ h : E n, ‖h‖ ≤ s → |Δ h f x| ≤ C) : |R s f x| ≤ C := by
  have h := T_bound_local (hf.sub (continuous_const (y := f x)).locallyIntegrable)
    hs (x := x) (C := C) (fun z hz => by
      have hc := hb (z-x) (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)
      simpa [Δ] using hc)
  rw [T_sub hf continuous_const.locallyIntegrable, T_const n hs, Pi.sub_apply, abs_sub_comm] at h
  exact h

lemma coord_cd (hf : ContDiff ℝ ∞ f) (I : List (Fin n)) : ContDiff ℝ ∞ (coordDeriv I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih =>
    rw [coordDeriv]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma coord_cc (hf : HasCompactSupport f) (I : List (Fin n)) :
    HasCompactSupport (coordDeriv I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact ih.fderiv_apply ℝ _

lemma coord_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (I : List (Fin n)) :
    coordDeriv I (f - g) = coordDeriv I f - coordDeriv I g := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext z
    simp only [coordDeriv, ih, Pi.sub_apply]
    rw [fderiv_sub ((coord_cd hf I).differentiable (by simp) z)
      ((coord_cd hg I).differentiable (by simp) z)]
    rfl

lemma coord_translate (I : List (Fin n)) (h : E n) (f : E n → ℝ) :
    coordDeriv I (fun x => f (x+h)) = fun x => coordDeriv I f (x+h) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext z
    simp only [coordDeriv, ih, fderiv_comp_add_right]

lemma coord_diff (hf : ContDiff ℝ ∞ f) (I : List (Fin n)) (h : E n) :
    coordDeriv I (Δ h f) = Δ h (coordDeriv I f) := by
  have hd : ContDiff ℝ ∞ (fun x => f (x+h)) := hf.comp (contDiff_id.add contDiff_const)
  rw [show Δ h f = (fun x => f (x+h)) - f from rfl, coord_sub hd hf, coord_translate]
  rfl

lemma coord_reflect (hf : ContDiff ℝ ∞ f) (I : List (Fin n)) (x : E n) :
    coordDeriv I (fun y => f (x-y)) = fun y => (-1:ℝ)^I.length * coordDeriv I f (x-y) := by
  induction I with
  | nil => simp [coordDeriv]
  | cons i I ih =>
    have hd := (coord_cd hf I).differentiable (by simp)
    have he : Differentiable ℝ (fun y => x - y) :=
      by fun_prop
    funext y
    simp only [coordDeriv, ih, List.length_cons]
    rw [fderiv_const_mul (a := fun z => coordDeriv I f (x-z)) ((hd.comp he) y)]
    have hv : fderiv ℝ (fun z => coordDeriv I f (x-z)) y =
        -(fderiv ℝ (coordDeriv I f) (x-y)) := by
      change fderiv ℝ ((coordDeriv I f) ∘ (fun z => x-z)) y = _
      rw [fderiv_comp y (hd _) (he _), fderiv_const_sub x]
      ext u
      simp
    rw [hv]
    simp [pow_succ]

lemma coord_conv (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (I : List (Fin n)) :
    coordDeriv I (f ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] g) = f ⋆[(ContinuousLinearMap.mul ℝ ℝ), volume] coordDeriv I g := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have hd := coord_cd hg I
    have hh := coord_cc hc I
    funext z
    simp only [coordDeriv, ih]
    rw [(hh.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf (hd.of_le (by simp)) z).fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hh.fderiv ℝ) (hd.continuous_fderiv (by simp)) z _

lemma weak_T (hf : LocallyIntegrable f volume) (hw : HasWeakDerivatives k f D)
    {I : List (Fin n)} (hi : I.length = k) (s : ℝ) :
    coordDeriv I (T s f) = T s (D I) := by
  funext z
  have hc : ContDiff ℝ ∞ (fun y => ker n s (z-y)) :=
    (ker_cd n s).comp (contDiff_const.sub contDiff_id)
  have ha := (hw I hi).2 (fun y => ker n s (z-y)) hc
    ((ker_cc n s).comp_homeomorph (Homeomorph.subLeft z))
  rw [coord_reflect (ker_cd n s), hi] at ha
  simp only [mul_left_comm (f _) ((-1:ℝ)^k)] at ha
  rw [integral_const_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at ha
  rw [T, coord_conv hf (ker_cd n s) (ker_cc n s), convolution_mul, T_apply]
  exact ha.symm

/-- Commutation lets us use just the ordered multi-indices appearing in
the sum of mean oscillations. We commute derivatives of smooth functions
only, so there is no need to choose consistent weak representatives. -/
lemma coord_perm (hf : ContDiff ℝ ∞ f) {I J : List (Fin n)} (h : I.Perm J) :
    coordDeriv I f = coordDeriv J f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [coordDeriv, ih]
  | trans _ _ hi hj => exact hi.trans hj
  | swap i j I =>
    funext x
    have hd := coord_cd hf I
    have he := (hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hs := hd.contDiffAt.isSymmSndFDerivAt (x := x)
      (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
    simp only [coordDeriv, fderiv_clm_apply he (differentiableAt_const _),
      fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact hs _ _

def indexList (m : Fin n → Fin (k+1)) :=
  (List.ofFn fun i : Fin n => i).flatMap fun i => List.replicate (m i).val i

lemma indexList_perm (I : List (Fin n)) (hi : I.length = k) :
    ∃ m : Fin n → Fin (k+1), (∑ i, (m i).val) = k ∧ I.Perm (indexList m) := by
  let m : Fin n → Fin (k+1) := fun i => ⟨I.count i, Nat.lt_succ_of_le
    (List.count_le_length.trans_eq hi)⟩
  have hp : I.Perm (indexList m) := by
    rw [List.perm_iff_count]
    intro i
    rw [indexList, List.count_flatMap, List.map_ofFn, List.sum_ofFn]
    simp [List.count_replicate, m]
  refine ⟨m, ?_, hp⟩
  have hh := hp.length_eq.symm.trans hi
  rw [indexList, List.length_flatMap, List.map_ofFn, List.sum_ofFn] at hh
  simpa using hh

lemma bmo_index (D : DerivativeData n) (m : Fin n → Fin (k+1))
    (hm : (∑ i, (m i).val) = k) : bmo (D (indexList m)) ≤ derivBMO k D := by
  unfold derivBMO
  exact Finset.single_le_sum (f := fun j => bmo (D (indexList j))) (fun _ _ => bot_le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)

lemma tensor_index (D : DerivativeData n) (I : List (Fin n)) (hi : I.length = k) (x : E n) :
    ‖D I x‖ ≤ derivTensorNorm k D x := by
  subst k
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, derivTensorNorm]
  exact Real.sqrt_le_sqrt (by
    simpa using Finset.single_le_sum
      (f := fun j : Fin I.length → Fin n => (D (List.ofFn j) x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get))

/-- Bounds for arbitrary mixed forward differences with step lengths at
most b. No regularity hypothesis is built into the bound. -/
def Mixed (b : ℝ) (C : ℝ) : ℕ → (E n → ℝ) → Prop
  | 0, f => ∀ x, |f x| ≤ C
  | k+1, f => ∀ h, ‖h‖ ≤ b → Mixed b C k (Δ h f)

lemma Mixed.mono (h : Mixed b A k f) (ha : A ≤ B) : Mixed b B k f := by
  induction k generalizing f with
  | zero => exact fun x => (h x).trans ha
  | succ k ih => exact fun x hx => ih (h x hx)

lemma Mixed.add (hf : Mixed b A k f) (hg : Mixed b B k g) :
    Mixed b (A+B) k (f+g) := by
  induction k generalizing f g with
  | zero => exact fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  | succ k ih =>
    intro h hh
    rw [show Δ h (f+g) = Δ h f + Δ h g by ext; simp only [Δ, Pi.add_apply]; ring]
    exact ih (hf h hh) (hg h hh)

lemma Mixed.sub (hf : Mixed b A k f) (hg : Mixed b B k g) :
    Mixed b (A+B) k (f-g) := by
  induction k generalizing f g with
  | zero => exact fun x => (abs_sub _ _).trans (add_le_add (hf x) (hg x))
  | succ k ih =>
    intro h hh
    rw [show Δ h (f-g) = Δ h f - Δ h g by ext; simp only [Δ, Pi.sub_apply]; ring]
    exact ih (hf h hh) (hg h hh)

lemma mixed_of_zero (hb : 0 ≤ C) : Mixed b C k (0 : E n → ℝ) := by
  induction k with
  | zero => simpa [Mixed]
  | succ k ih =>
    intro h _
    rw [show Δ h (0 : E n → ℝ) = 0 by ext; simp [Δ]]
    exact ih

lemma Mixed.single (hf : Mixed b C k f) (hh : ‖h‖ ≤ b) (x : E n) :
    |(Δ h)^[k] f x| ≤ C := by
  induction k generalizing f with
  | zero => exact hf x
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hf h hh)

lemma Δ_cont (hf : Continuous f) (h : E n) : Continuous (Δ h f) :=
  (hf.comp (continuous_id.add continuous_const)).sub hf

lemma Δ_cd (hf : ContDiff ℝ ∞ f) (h : E n) : ContDiff ℝ ∞ (Δ h f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

lemma Mixed.avg (hm : Mixed b C k f) (hf : Continuous f) (hs : 0 < s) :
    Mixed b C k (T s f) := by
  induction k generalizing f with
  | zero => exact fun _ => T_bound_local hf.locallyIntegrable hs (fun z _ => hm z)
  | succ k ih =>
    intro h hh
    rw [← T_diff hf.locallyIntegrable]
    exact ih (hm h hh) (Δ_cont hf h)

lemma Mixed.drop (hm : Mixed b C (k+1) f) (hf : Continuous f) (hs : 0 < s)
    (hb : s ≤ b) : Mixed b C k (R s f) := by
  induction k generalizing f with
  | zero =>
    intro x
    exact R_bound_local hf.locallyIntegrable hs fun h hh => hm h (hh.trans hb) x
  | succ k ih =>
    intro h hh
    rw [← R_diff hf.locallyIntegrable]
    exact ih (hm h hh) (Δ_cont hf h)

lemma Mixed.iter_drop (hm : Mixed b C (k+l) f) (hf : Continuous f) (hs : 0 < s)
    (hb : s ≤ b) : Mixed b C k ((R s)^[l] f) := by
  induction l generalizing f with
  | zero => exact hm
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hm.drop hf hs hb) (hf.sub (T_cd hf.locallyIntegrable s).continuous)

lemma op_norm (a : E n →L[ℝ] ℝ) (hb : 0 ≤ C)
    (hc : ∀ i : Fin n, |a (EuclideanSpace.single i 1)| ≤ C) : ‖a‖ ≤ n*C := by
  apply a.opNorm_le_bound (by positivity)
  intro y
  have he : (∑ i : Fin n, (y i) • (EuclideanSpace.single i (1:ℝ) : E n)) = y := by
    ext j
    simp [Pi.single_apply]
  calc
    ‖a y‖ = ‖∑ i : Fin n, (y i) • a (EuclideanSpace.single i 1)‖ := by
      rw [← show a (∑ i : Fin n, (y i) • (EuclideanSpace.single i (1:ℝ) : E n)) = a y
        by rw [he], map_sum]
      simp only [map_smul]
    _ ≤ ∑ _i : Fin n, C * ‖y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, mul_comm, Real.norm_eq_abs (a _)]
      exact mul_le_mul (hc i) (PiLp.norm_apply_le y i) (norm_nonneg _) hb
    _ = n*C*‖y‖ := by simp [mul_assoc]

lemma diff_mvt (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ C)
    (hd : ∀ i : Fin n, ∀ z, |fderiv ℝ f z (EuclideanSpace.single i 1)| ≤ C)
    (hh : ‖h‖ ≤ b) (x : E n) : |Δ h f x| ≤ n*b*C := by
  have he := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => op_norm (fderiv ℝ f z) hc (fun i => hd i z))
    (mem_univ x) (mem_univ (x+h))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at he
  rw [mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left hh (by positivity))

lemma mixed_mvt (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ I : List (Fin n), I.length = k → ∀ z, |coordDeriv I f z| ≤ C) :
    Mixed b ((n*b)^k*C) k f := by
  induction k generalizing C f with
  | zero =>
    simp only [pow_zero, one_mul]
    exact hd [] rfl
  | succ k ih =>
    intro h hh
    rw [pow_succ, mul_assoc]
    refine ih (Δ_cd hf h) (by positivity) ?_
    intro I hI z
    rw [coord_diff hf]
    exact diff_mvt (coord_cd hf I) hc (fun i => hd (i::I) (by simp [hI])) hh z

/-- Euclidean ball constants. -/
def unitVol (n : ℕ) : ℝ := volume.real (ball (0:E n) 1)
def dblVol (n : ℕ) : ℝ := 2^n * unitVol n
def gain (n : ℕ) : ℝ := 2^n * 2^n / unitVol n

lemma unitVol_pos (n : ℕ) : 0 < unitVol n :=
  ENNReal.toReal_pos (volume.measure_pos_of_mem_nhds
    (ball_mem_nhds (0:E n) zero_lt_one)).ne' measure_ball_lt_top.ne

lemma dblVol_pos (n : ℕ) : 0 < dblVol n := mul_pos (by positivity) (unitVol_pos _)

lemma gain_pos (n : ℕ) : 0 < gain n := div_pos (by positivity) (unitVol_pos _)

lemma vol_ball (x : E n) (hs : 0 < s) :
    volume.real (ball x s) = s^n * unitVol n := by
  rw [unitVol, measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos _ x hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

lemma vol_double (x : E n) (hs : 0 < s) :
    volume.real (ball x (2*s)) = dblVol n * s^n := by
  rw [vol_ball x (by positivity), dblVol, mul_pow]
  ring

lemma scaled_ker (hs : 0 < s) (ht : s/2 ≤ t) (x : E n) :
    ker n t x ≤ gain n / s^n := by
  have hp := (half_pos hs).trans_le ht
  have hm : (s/2)^n * unitVol n ≤ volume.real (closedBall (0:E n) t) := by
    rw [← vol_ball (0:E n) (half_pos hs)]
    exact measureReal_mono ((ball_subset_ball ht).trans ball_subset_closedBall)
      measure_closedBall_lt_top.ne
  have hv := unitVol_pos n
  refine (ker_le hp x).trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity) hm).trans_eq ?_)
  unfold gain
  rw [div_pow]
  field_simp

/-- One scale also controls averages of comparable radii at nearby points. -/
lemma local_average (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (ht : s/2 ≤ t) (ht' : t ≤ s) {y : E n} (hy : dist y x ≤ s)
    (hB : ∫ z in ball x (2*s), |f z| ≤ B * s^n) :
    |T t f y| ≤ gain n * B := by
  let U := ball x (2*s)
  have hi : IntegrableOn (fun z => |f z|) U :=
    ((hf.integrableOn_isCompact (isCompact_closedBall x (2*s))).mono_set
      ball_subset_closedBall).abs
  have hsub (z : E n) (hz : ker n t (y-z) ≠ 0) : z ∈ U := by
    have h : y-z ∈ Function.support (ker n t) := hz
    rw [ker_support n ((half_pos hs).trans_le ht), mem_ball_zero_iff, ← dist_eq_norm,
      dist_comm] at h
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))
  rw [T_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ = ∫ z in U, ‖f z * ker n t (y-z)‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      simp [show ker n t (y-z) = 0 from by_contra (fun h => hz (hsub z h))]
    _ ≤ ∫ z in U, |f z| * (gain n / s^n) := by
      refine integral_mono (T_int hf t y).norm.integrableOn (hi.mul_const _) ?_
      intro z
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ker_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (scaled_ker hs ht _) (abs_nonneg _)
    _ ≤ B * s^n * (gain n / s^n) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hB (div_nonneg (gain_pos _).le (by positivity))
    _ = _ := by field_simp

lemma local_centered (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (ht : s/2 ≤ t) (ht' : t ≤ s) {y : E n} (hy : dist y x ≤ s) {a : ℝ}
    (hB : ∫ z in ball x (2*s), |f z - a| ≤ B * s^n) :
    |T t f y - a| ≤ gain n * B := by
  have he := local_average (hf.sub (continuous_const (y := a)).locallyIntegrable)
    hs ht ht' hy hB
  rwa [T_sub hf continuous_const.locallyIntegrable, T_const n ((half_pos hs).trans_le ht)] at he

def lpFactor (n : ℕ) (q : ℝ) := dblVol n ^ (1 - 1/q)

lemma lpFactor_pos (n : ℕ) (q : ℝ) : 0 < lpFactor n q :=
  Real.rpow_pos_of_pos (dblVol_pos _) _

lemma lp_local (hq : 1 ≤ q) (hf : AEStronglyMeasurable f volume) {M : ℝ≥0∞}
    (he : eLpNorm f (ENNReal.ofReal q) volume ≤ M) (hm : M ≠ ⊤)
    (x : E n) (hs : 0 < s) :
    ∫ y in ball x (2*s), |f y| ≤ lpFactor n q * M.toReal * s ^ (-(n:ℝ)/q) * s^n := by
  let U := ball x (2*s)
  have hz : 0 ≤ q := by linarith
  have hh : 0 ≤ 1 - 1/q := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hq |>.trans
    (by norm_num))
  have hb : eLpNorm f 1 (volume.restrict U) ≤ M * volume U ^ (1 - 1/q) := by
    have ht := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.one_le_ofReal.mpr hq) (hf.restrict (s := U))
    rw [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal hz,
      Measure.restrict_apply_univ] at ht
    exact ht.trans (mul_le_mul_left
      ((eLpNorm_mono_measure f Measure.restrict_le_self).trans he) _)
  have hu : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hm
    (ENNReal.rpow_ne_top_of_nonneg hh hu)) hb
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def] at h
  calc
    _ = (eLpNorm f 1 (volume.restrict U)).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hf.restrict]
      simp only [Real.norm_eq_abs, U]
    _ ≤ M.toReal * volume.real U ^ (1 - 1/q) := h
    _ = _ := by
      rw [show volume.real U = _ from vol_double x hs, Real.mul_rpow (dblVol_pos n).le
        (pow_nonneg hs.le _), ← Real.rpow_natCast_mul hs.le,
        show (n:ℝ)*(1-1/q) = -(n:ℝ)/q + n by ring, Real.rpow_add hs,
        Real.rpow_natCast, lpFactor]
      ring

lemma bmo_local {M : ℝ≥0∞} (he : bmo f ≤ M) (hm : M ≠ ⊤) (x : E n) (hs : 0 < s) :
    ∃ a : ℝ, ∫ y in ball x (2*s), |f y - a| ≤ dblVol n * M.toReal * s ^ (0:ℝ) * s^n := by
  let U := ball x (2*s)
  let a := ⨍ y in U, f y
  let G := fun y => |f y - a|
  have hb : ENNReal.ofReal (⨍ y in U, G y) ≤ M := by
    refine le_trans ?_ he
    unfold bmo
    exact le_iSup₂_of_le x (⟨2*s, by positivity⟩ : {r : ℝ // 0 < r}) le_rfl
  have hi : (⨍ y in U, G y) ≤ M.toReal := (ENNReal.ofReal_le_iff_le_toReal hm).mp hb
  have hv : 0 < volume.real U := by
    rw [show volume.real U = _ from vol_double x hs]
    exact mul_pos (dblVol_pos _) (pow_pos hs _)
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv] at hi
  refine ⟨a, hi.trans_eq ?_⟩
  rw [show volume.real U = _ from vol_double x hs, Real.rpow_zero]
  ring

/-- A local oscillation estimate for a representative of each weak derivative,
allowing any permutation of its coordinates. -/
def Osc (k : ℕ) (a B : ℝ) (D : DerivativeData n) :=
  ∀ I : List (Fin n), I.length = k → ∃ J, I.Perm J ∧
    ∀ (x : E n) (s : ℝ), 0 < s → ∃ c : ℝ,
      ∫ z in ball x (2*s), |D J z - c| ≤ B * s^a * s^n

lemma bmo_osc (h : derivBMO k D < ⊤) :
    Osc k 0 (dblVol n * (derivBMO k D).toReal) D := by
  intro I hI
  obtain ⟨m, hm, hp⟩ := indexList_perm I hI
  exact ⟨_, hp, fun x _ hs => bmo_local (bmo_index D m hm) h.ne x hs⟩

lemma sob_osc (hr : 1 ≤ r) (hw : HasWeakDerivatives k f D)
    (h : eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume < ⊤) :
    Osc k (-(n:ℝ)/r) (lpFactor n r *
      (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) D := by
  intro I hI
  refine ⟨I, List.Perm.refl _, fun x s hs => ⟨0, ?_⟩⟩
  simp only [sub_zero]
  exact lp_local hr (hw I hI).1.aestronglyMeasurable (eLpNorm_mono
    (fun y => (tensor_index D I hI y).trans (Real.le_norm_self _))) h.ne x hs

variable {a u₁ u₂ : ℝ}

lemma osc_pair (hf : LocallyIntegrable f volume) (hw : HasWeakDerivatives k f D)
    (ho : Osc k a B D) (hs : 0 < s)
    (h₁ : s/2 ≤ u₁) (h₁' : u₁ ≤ s) (h₂ : s/2 ≤ u₂) (h₂' : u₂ ≤ s)
    (I : List (Fin n)) (hi : I.length = k) (y z : E n) (hy : dist y z ≤ s) :
    |coordDeriv I (T u₁ f) y - coordDeriv I (T u₂ f) z| ≤ 2 * gain n * B * s^a := by
  obtain ⟨J, hp, hj⟩ := ho I hi
  have hJ := hp.length_eq.symm.trans hi
  rw [coord_perm (T_cd hf u₁) hp, coord_perm (T_cd hf u₂) hp,
    weak_T hf hw hJ, weak_T hf hw hJ]
  obtain ⟨c, hc⟩ := hj z s hs
  have hd := (hw J hJ).1
  have hA := local_centered hd hs h₁ h₁' hy hc
  have hB := local_centered hd hs h₂ h₂' (show dist z z ≤ s by simpa using hs.le) hc
  refine (abs_sub_le _ c _).trans ?_
  rw [abs_sub_comm c]
  linarith

def cost (n k : ℕ) := (n:ℝ)^k * (2 * gain n)

lemma cost_pos (hn : 0 < n) (k : ℕ) : 0 < cost n k :=
  mul_pos (by positivity) (mul_pos (by norm_num) (gain_pos n))

lemma cost_eq (n k : ℕ) (a B : ℝ) (hs : 0 < s) :
    (n*s)^k * (2 * gain n * B * s^a) = cost n k * B * s ^ ((k:ℝ)+a) := by
  rw [mul_pow, Real.rpow_add hs, Real.rpow_natCast, cost]
  ring

lemma osc_scales (hf : LocallyIntegrable f volume) (hw : HasWeakDerivatives k f D)
    (ho : Osc k a B D) (hb : 0 ≤ B) (hs : 0 < s) :
    Mixed s (cost n k * B * s ^ ((k:ℝ)+a)) k (T (s/2) f - T s f) := by
  rw [← cost_eq n k a B hs]
  have hg := gain_pos n
  refine mixed_mvt ((T_cd hf _).sub (T_cd hf _)) (by positivity) hs.le ?_
  intro I hi y
  rw [coord_sub (T_cd hf _) (T_cd hf _), Pi.sub_apply]
  exact osc_pair hf hw ho hs le_rfl (half_le_self hs.le) (half_le_self hs.le)
    le_rfl I hi y y (by simpa using hs.le)

lemma osc_shift (hf : LocallyIntegrable f volume) (hw : HasWeakDerivatives k f D)
    (ho : Osc k a B D) (hb : 0 ≤ B) (hs : 0 < s) :
    Mixed s (cost n k * B * s ^ ((k:ℝ)+a)) (k+1) (T s f) := by
  rw [← cost_eq n k a B hs]
  have hg := gain_pos n
  intro h hh
  refine mixed_mvt (Δ_cd (T_cd hf _) h) (by positivity) hs.le ?_
  intro I hi y
  rw [coord_diff (T_cd hf _), Δ]
  exact osc_pair hf hw ho hs (half_le_self hs.le) le_rfl (half_le_self hs.le)
    le_rfl I hi (y+h) y (by simpa [dist_eq_norm] using hh)

lemma lp_T (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) volume) (hs : 0 < s) :
    Mixed s (gain n * (lpFactor n q * (eLpNorm f (ENNReal.ofReal q) volume).toReal *
      s ^ (-(n:ℝ)/q))) 0 (T s f) := by
  intro x
  exact local_average (hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hq)) hs
    (half_le_self hs.le) le_rfl (show dist x x ≤ s by simpa using hs.le)
    (lp_local hq hf.1 le_rfl hf.2.ne x hs)

lemma P_cont (hf : LocallyIntegrable f volume) (s : ℝ) (l : ℕ) : Continuous (P s l f) := by
  induction l with
  | zero => simp [P]; exact continuous_const
  | succ l ih =>
    rw [P_succ hf]
    exact (T_cd hf s).continuous.add (ih.sub (T_cd ih.locallyIntegrable s).continuous)

lemma P_mixed (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (hm : Mixed b C k (T s f)) (l : ℕ) :
    Mixed b (((2:ℝ)^l - 1) * C) k (P s l f) := by
  induction l with
  | zero =>
    simpa [P] using (mixed_of_zero (n := n) (b := b) (k := k) (le_refl (0:ℝ)))
  | succ l ih =>
    rw [P_succ hf]
    have ha := ih.avg (P_cont hf s l) hs
    have hd := hm.add (ih.sub ha)
    exact hd.mono (by rw [pow_succ]; exact le_of_eq (by ring))

lemma iterR_sub (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (s : ℝ) (l : ℕ) : (R s)^[l] (f-g) = (R s)^[l] f - (R s)^[l] g := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact R_sub (iterR_li hf s l) (iterR_li hg s l) s

/-- The divided difference identity for powers of two commuting operators. -/
lemma P_step (hf : LocallyIntegrable f volume) (s t : ℝ) (l : ℕ) :
    P s (l+1) f - P t (l+1) f =
      R t (P s l f - P t l f) + (R s)^[l] (T s f - T t f) := by
  rw [R_sub (P_li hf _ _) (P_li hf _ _), iterR_sub (T_li hf s) (T_li hf t),
    ← T_iterR hf s s, ← T_iterR hf s t]
  unfold P
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    R_sub hf (iterR_li hf s l), R_sub hf (iterR_li hf t l)]
  unfold R
  abel

lemma P_compare (hf : LocallyIntegrable f volume)
    (hs : 0 < s) (ht : 0 < t) (hb : s ≤ b) (hb' : t ≤ b)
    (k l : ℕ) (hm : Mixed b C (k+l) (T s f - T t f)) :
    Mixed b (↑(l+1:ℕ) * C) k (P s (l+1) f - P t (l+1) f) := by
  induction l generalizing k with
  | zero =>
    simpa [P, R, sub_sub_cancel] using hm
  | succ l ih =>
    rw [P_step hf]
    have he : k + (l+1) = k+1 + l := by omega
    have hi := ih (k+1) (he ▸ hm)
    have hc := (P_cont hf s (l+1)).sub (P_cont hf t (l+1))
    have hd := hi.drop hc ht hb'
    have hu := hm.iter_drop ((T_cd hf s).continuous.sub (T_cd hf t).continuous) hs hb
    exact (hd.add hu).mono (by push_cast; exact le_of_eq (by ring))

lemma near_P (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (x : E n) (a b : ℝ) (ht : ∀ y, dist y x ≤ b → |T s f y - a| ≤ C) (l : ℕ)
    (y : E n) (hy : dist y x + l*s ≤ b) :
    |P s (l+1) f y - a| ≤ ((2:ℝ)^(l+1)-1)*C := by
  induction l generalizing y with
  | zero =>
    simp only [Nat.zero_add, P, Function.iterate_one, R, sub_sub_cancel, pow_one]
    rw [show (2:ℝ) - 1 = 1 by norm_num, one_mul]
    exact ht y (by simpa using hy)
  | succ l ih =>
    push_cast at hy
    have hi := ih y (by linarith)
    have hlocal : ∀ z ∈ ball y s, |(P s (l+1) f - (fun _ : E n => a)) z| ≤ ((2:ℝ)^(l+1)-1)*C := by
      intro z hz
      exact ih z (by rw [mem_ball] at hz; linarith [dist_triangle z y x])
    have him := P_li hf s (l+1)
    have hu := T_bound_local (him.sub continuous_const.locallyIntegrable) hs hlocal
    rw [T_sub him continuous_const.locallyIntegrable, T_const n hs, Pi.sub_apply] at hu
    have hv := ht y (by nlinarith [(Nat.cast_nonneg (α := ℝ) l)])
    rw [P_succ hf, R, Pi.add_apply, Pi.sub_apply,
      show T s f y + (P s (l+1) f y - T s (P s (l+1) f) y) - a =
        (T s f y - a) + ((P s (l+1) f y - a) - (T s (P s (l+1) f) y - a)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hv ((abs_sub _ _).trans
      (add_le_add hi hu))).trans_eq (by rw [pow_succ _ (l+1)]; ring))

lemma vol_closed (hn : 0 < n) (x : E n) (hs : 0 < s) :
    volume.real (closedBall x s) = s^n * unitVol n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [unitVol, measureReal_def, measureReal_def, Measure.addHaar_closedBall _ x hs.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

lemma near_T (hn : 0 < n) (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (x y : E n) (l : ℕ) (hy : dist y x ≤ l*s) :
    |T s f y - f x| ≤ gain n * ((((l:ℝ)+2)^n * unitVol n) *
      (⨍ z in closedBall x ((l+2:ℝ)*s), ‖f z - f x‖)) := by
  let U := closedBall x ((l+2:ℝ)*s)
  have hu : ball y (2*s) ⊆ U := by
    intro z hz
    rw [mem_ball] at hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x])
  refine local_centered hf hs (half_le_self hs.le) le_rfl
    (show dist y y ≤ s by simpa using hs.le) ?_
  have hj := hf.sub (continuous_const (y := f x)).locallyIntegrable
  have hi : IntegrableOn (fun z => |f z - f x|) U :=
    (hj.integrableOn_isCompact (isCompact_closedBall _ _)).abs
  refine (integral_mono_measure (Measure.restrict_mono hu le_rfl)
    (ae_of_all _ fun z => abs_nonneg (f z - f x)) hi).trans_eq ?_
  rw [setAverage_eq, smul_eq_mul, vol_closed hn x (by positivity), mul_pow]
  simp only [Real.norm_eq_abs, U]
  have hv := unitVol_pos n
  field_simp

def scaleAt (s : ℝ) (j : ℕ) := s * (1/2:ℝ)^j

lemma scaleAt_pos (hs : 0 < s) (j : ℕ) : 0 < scaleAt s j := by unfold scaleAt; positivity

lemma scaleAt_succ (s : ℝ) (j : ℕ) : scaleAt s (j+1) = scaleAt s j / 2 := by
  simp only [scaleAt, pow_succ]
  ring

lemma scaleAt_limit (s : ℝ) : Tendsto (scaleAt s) atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => s * (1/2:ℝ)^j) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul s

def tailCost (n k : ℕ) (p : ℝ) :=
  ↑(k+1:ℕ) * cost n k / (1 - (1/2:ℝ)^p)

lemma tailCost_pos (hn : 0 < n) (hp : 0 < p) : 0 < tailCost n k p :=
  div_pos (mul_pos (by positivity) (cost_pos hn k)) (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp))

lemma dyadic_step {a : ℝ} (hf : LocallyIntegrable f volume) (hw : HasWeakDerivatives k f D)
    (ho : Osc k a B D) (hb : 0 ≤ B) (hs : 0 < s) (x : E n) (j : ℕ) :
    dist (P (scaleAt s j) (k+1) f x) (P (scaleAt s (j+1)) (k+1) f x) ≤
      ↑(k+1:ℕ) * cost n k * B * s^((k:ℝ)+a) * ((1/2:ℝ)^((k:ℝ)+a))^j := by
  have ht := scaleAt_pos hs j
  have hd := P_compare hf (half_pos ht) ht (half_le_self ht.le) le_rfl 0 k
    (by rw [zero_add]; exact osc_scales hf hw ho hb ht)
  rw [scaleAt_succ, dist_comm, Real.dist_eq]
  refine (hd x).trans_eq ?_
  rw [scaleAt, Real.mul_rpow hs.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ), Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  ring

lemma ae_P_tendsto (hn : 0 < n) (hf : LocallyIntegrable f volume) (hs : 0 < s)
    (k : ℕ) :
    ∀ᵐ x ∂volume, Tendsto (fun j => P (scaleAt s j) (k+1) f x) atTop (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with x hx
  have hr : Tendsto (fun j => ((k:ℝ)+2) * scaleAt s j) atTop (𝓝 0) := by
    simpa using (scaleAt_limit s).const_mul ((k:ℝ)+2)
  have hr' : Tendsto (fun j => ((k:ℝ)+2) * scaleAt s j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun j =>
      mul_pos (by positivity) (scaleAt_pos hs j)⟩
  have h := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hr'
  have h' := (((h.const_mul (((k:ℝ)+2)^n * unitVol n)).const_mul (gain n)).const_mul
    ((2:ℝ)^(k+1)-1))
  simp only [mul_zero, Function.comp_def] at h'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h'
  rw [Real.norm_eq_abs]
  exact near_P hf (scaleAt_pos hs j) x (f x) (k * scaleAt s j)
    (fun y hy => near_T hn hf (scaleAt_pos hs j) x y k hy) k x (by simp)

lemma P_error {a : ℝ} (hn : 0 < n) (hf : LocallyIntegrable f volume)
    (hw : HasWeakDerivatives k f D) (ho : Osc k a B D) (hb : 0 ≤ B)
    (hp : 0 < (k:ℝ)+a) (hs : 0 < s) :
    ∀ᵐ x ∂volume,
      |f x - P s (k+1) f x| ≤ tailCost n k (k+a) * B * s^((k:ℝ)+a) := by
  filter_upwards [ae_P_tendsto hn hf hs k] with x hx
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp) (dyadic_step hf hw ho hb hs x) hx
  rw [show scaleAt s 0 = s by simp [scaleAt], dist_comm, Real.dist_eq] at h
  exact h.trans_eq (by unfold tailCost; ring)

lemma iter_diff_sub (h : E n) (f g : E n → ℝ) (k : ℕ) :
    (Δ h)^[k] (f-g) = (Δ h)^[k] f - (Δ h)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    ext
    simp only [Δ, Pi.sub_apply]
    ring

lemma ae_iter_diff (hf : ∀ᵐ x ∂volume, |f x| ≤ C) (h : E n) (k : ℕ) :
    ∀ᵐ x ∂volume, |(Δ h)^[k] f x| ≤ 2^k * C := by
  induction k with
  | zero => simpa
  | succ k ih =>
    filter_upwards [ih, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae ih]
      with x hx hy
    rw [Function.iterate_succ_apply', Δ, pow_succ]
    exact (abs_sub _ _).trans ((add_le_add hy hx).trans_eq (by ring))

def magnitude (n k : ℕ) (q : ℝ) :=
  ((2:ℝ)^(k+1)-1) * gain n * lpFactor n q

def increment (n k : ℕ) (p : ℝ) :=
  (2:ℝ)^(k+1) * tailCost n k p + ((2:ℝ)^(k+1)-1) * cost n k

lemma magnitude_pos (n k : ℕ) (q : ℝ) : 0 < magnitude n k q :=
  mul_pos (mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)))
    (gain_pos n)) (lpFactor_pos n q)

lemma increment_pos (hn : 0 < n) (k : ℕ) (hp : 0 < p) : 0 < increment n k p :=
  add_pos (mul_pos (by positivity) (tailCost_pos hn hp))
    (mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))) (cost_pos hn k))

variable {a : ℝ}

lemma ae_sup_bound (hn : 0 < n) (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hw : HasWeakDerivatives k f D) (ho : Osc k a B D) (hb : 0 ≤ B)
    (hp : 0 < (k:ℝ)+a) (hs : 0 < s) :
    ∀ᵐ x ∂volume, |f x| ≤
      magnitude n k q * (eLpNorm f (ENNReal.ofReal q) volume).toReal * s ^ (-(n:ℝ)/q) +
      tailCost n k (k+a) * B * s^((k:ℝ)+a) := by
  have hli := hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hq)
  filter_upwards [P_error hn hli hw ho hb hp hs] with x hx
  have hu := P_mixed hli hs (lp_T hq hf hs) (k+1) x
  rw [show f x = (f x - P s (k+1) f x) + P s (k+1) f x by ring]
  exact (abs_add_le _ _).trans ((add_le_add hx hu).trans_eq (by unfold magnitude; ring))

lemma ae_inc_bound (hn : 0 < n) (hf : LocallyIntegrable f volume)
    (hw : HasWeakDerivatives k f D) (ho : Osc k a B D) (hb : 0 ≤ B)
    (hp : 0 < (k:ℝ)+a) (hh : h ≠ 0) :
    ∀ᵐ x ∂volume, |(Δ h)^[k+1] f x| ≤ increment n k (k+a) * B * ‖h‖^((k:ℝ)+a) := by
  have hs := norm_pos_iff.mpr hh
  have he := ae_iter_diff (f := f - P ‖h‖ (k+1) f) (P_error hn hf hw ho hb hp hs) h (k+1)
  rw [iter_diff_sub] at he
  filter_upwards [he] with x hx
  have hu := (P_mixed hf hs (osc_shift hf hw ho hb hs) (k+1)).single (h := h) le_rfl x
  rw [Pi.sub_apply] at hx
  have hv (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  exact (hv _ _).trans ((add_le_add hx hu).trans_eq
    (by unfold increment; ring))

variable {X Y Z H : ℝ}

lemma balance (hx : 0 < X) (hy : 0 < Y) (hp : 0 < p) (hb : 0 < b)
    (hθ : θ = p/(p+b)) (A B : ℝ) :
    ∃ s : ℝ, 0 < s ∧ A * X * s^(-b) + B * Y * s^p =
      (A+B) * X^θ * Y^(1-θ) := by
  let s := (X/Y) ^ (1/(p+b))
  have ht : 0 < p+b := by positivity
  have hd : 0 < X/Y := by positivity
  have hq : s^p = (X/Y)^θ := by
    rw [hθ, show p/(p+b) = 1/(p+b)*p by ring, Real.rpow_mul hd.le]
  have hr : s^(-b) = (X/Y)^(θ-1) := by
    rw [hθ, show p/(p+b)-1 = 1/(p+b)*(-b) by field_simp; ring, Real.rpow_mul hd.le]
  refine ⟨s, Real.rpow_pos_of_pos hd _, ?_⟩
  rw [hq, hr, Real.rpow_sub_one hd.ne', Real.div_rpow hx.le hy.le, Real.rpow_sub hy,
    Real.rpow_one]
  field_simp

/-- Use countably many near-optimal scales. This includes the cases where
one or both seminorms vanish, with no division by a zero seminorm. -/
lemma ae_optimize (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : 0 < p) (hb : 0 < b)
    (hθ : θ = p/(p+b)) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h : ∀ s : ℝ, 0 < s → ∀ᵐ x ∂volume, |f x| ≤ A*X*s^(-b) + B*Y*s^p) :
    ∀ᵐ x ∂volume, |f x| ≤ (A+B)*X^θ*Y^(1-θ) := by
  have hθ₀ : 0 < θ := hθ.symm ▸ div_pos hp (add_pos hp hb)
  have hθ₁ : θ < 1 := by rw [hθ]; exact (div_lt_one (by positivity)).mpr (by linarith)
  let e := fun j : ℕ => (1:ℝ)/(j+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have hm : ∀ᵐ x ∂volume, ∀ j : ℕ,
      |f x| ≤ (A+B)*(X+e j)^θ*(Y+e j)^(1-θ) := by
    refine ae_all_iff.mpr fun j => ?_
    obtain ⟨s, hs, hbal⟩ := balance (add_pos_of_nonneg_of_pos hx (he j))
      (add_pos_of_nonneg_of_pos hy (he j)) hp hb hθ A B
    filter_upwards [h s hs] with x hxx
    refine hxx.trans (le_trans ?_ hbal.le)
    have hj := he j
    gcongr <;> linarith
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htX : Tendsto (fun j => X+e j) atTop (𝓝 X) := by simpa using ht.const_add X
  have htY : Tendsto (fun j => Y+e j) atTop (𝓝 Y) := by simpa using ht.const_add Y
  filter_upwards [hm] with x hxx
  exact ge_of_tendsto (((htX.rpow_const (.inr hθ₀.le)).const_mul (A+B)).mul
    (htY.rpow_const (.inr (sub_nonneg.mpr hθ₁.le)))) (Eventually.of_forall hxx)

lemma combine (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hh : 0 < H)
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < p) (ht' : θ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ p) (h₁ : Z ≤ A*X^θ*Y^(1-θ)) (h₂ : Z ≤ B*Y*H^p) :
    Z ≤ (A^(1-α/p) * B^(α/p)) * X^(θ*(1-α/p)) * Y^((1-θ)*(1-α/p)+α/p) * H^α := by
  have hu := div_pos hα hp
  have hv := sub_nonneg.mpr ((div_le_one hp).mpr hα')
  calc
    Z = Z^(1-α/p) * Z^(α/p) := by
      rw [← Real.rpow_add_of_nonneg hz hv hu.le, sub_add_cancel, Real.rpow_one]
    _ ≤ (A*X^θ*Y^(1-θ))^(1-α/p) * (B*Y*H^p)^(α/p) :=
      mul_le_mul (Real.rpow_le_rpow hz h₁ hv) (Real.rpow_le_rpow hz h₂ hu.le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow ha.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hb.le hy, ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hh.le,
        mul_div_cancel₀ _ hp.ne', Real.rpow_add_of_nonneg hy
          (mul_nonneg (sub_nonneg.mpr ht') hv) hu.le]
      ring

lemma product_ofReal (hx : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {X Y : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤) :
    ENNReal.ofReal (A * X.toReal ^ p * Y.toReal ^ q) =
      ENNReal.ofReal A * X^p * Y^q := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq,
    ENNReal.ofReal_toReal hX, ENNReal.ofReal_toReal hY]

lemma essSup_bound (hf : ∀ᵐ x ∂volume, |f x| ≤ A) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal A := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs]

variable {a G : ℝ}

lemma interpolate (hn : 0 < n) (hq : 1 ≤ q) (hp : 0 < (k:ℝ)+a)
    (hθ : θ = ((k:ℝ)+a)/((k:ℝ)+a+n/q)) (hg : 0 < G)
    (M : DerivativeData n → ℝ≥0∞)
    (hm : ∀ (f : E n → ℝ) (D : DerivativeData n), HasWeakDerivatives k f D →
      M D < ⊤ → Osc k a (G*(M D).toReal) D) :
    InterpolationBounds (n := n) k q ((k:ℝ)+a) θ M := by
  let p := (k:ℝ)+a
  let A := magnitude n k q
  let B := tailCost n k p * G
  have hA : 0 < A := magnitude_pos _ _ _
  have hB : 0 < B := mul_pos (tailCost_pos hn hp) hg
  have hq₀ : 0 < q := by linarith
  have hb : 0 < (n:ℝ)/q := by positivity
  have ht : 0 < θ := by rw [hθ]; exact div_pos hp (add_pos hp hb)
  have ht' : θ < 1 := by rw [hθ, div_lt_one (add_pos hp hb)]; linarith
  have hs (f : E n → ℝ) (D : DerivativeData n)
      (hf : MemLp f (ENNReal.ofReal q) volume) (hw : HasWeakDerivatives k f D)
      (hd : M D < ⊤) :
      ∀ᵐ x ∂volume, |f x| ≤ (A+B)*(eLpNorm f (ENNReal.ofReal q) volume).toReal^θ*
        (M D).toReal^(1-θ) := by
    apply ae_optimize ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp hb hθ hA.le hB.le
    intro s h
    rw [← neg_div]
    simpa only [B, A, p, mul_assoc] using
      ae_sup_bound hn hq hf hw (hm f D hw hd) (by positivity) hp h
  constructor
  · refine ⟨A+B, add_pos hA hB, fun f D hf hw hd => ?_⟩
    exact (essSup_bound (hs f D hf hw hd)).trans_eq
      (product_ofReal (add_pos hA hB).le ht.le (sub_nonneg.mpr ht'.le) hf.2.ne hd.ne)
  intro α hα hα'
  let V := (2:ℝ)^(k+1) * (A+B)
  let W := increment n k p * G
  have hv : 0 < V := mul_pos (by positivity) (add_pos hA hB)
  have hw' : 0 < W := mul_pos (increment_pos hn _ hp) hg
  let C := V^(1-α/p) * W^(α/p)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun f D hf hw hd h hh => ?_⟩
  let X := eLpNorm f (ENNReal.ofReal q) volume
  let Y := M D
  have hinc : ∀ᵐ x ∂volume, |(Δ h)^[k+1] f x| ≤ C * X.toReal^(θ*(1-α/p)) *
      Y.toReal^((1-θ)*(1-α/p)+α/p) * ‖h‖^α := by
    filter_upwards [ae_iter_diff (hs f D hf hw hd) h (k+1),
      ae_inc_bound hn (hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hq)) hw
        (hm f D hw hd) (by positivity) hp hh] with x h₁ h₂
    apply combine ENNReal.toReal_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
      (norm_pos_iff.mpr hh) hv hw' hp ht'.le hα hα'
    · simpa only [V, X, Y, mul_assoc] using h₁
    · simpa only [W, Y, p, mul_assoc] using h₂
  have hu : 0 ≤ α/p := (div_pos hα hp).le
  have hu' : 0 ≤ 1-α/p := sub_nonneg.mpr ((div_le_one hp).mpr hα')
  refine (essSup_bound hinc).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),
    product_ofReal hc.le (mul_nonneg ht.le hu') (add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht'.le) hu') hu) hf.2.ne hd.ne]

end CorrectedAverage
end

open CorrectedAverage

theorem OMA.solution : type_of% @OMA.S_mo_84106.main := by
  intro n k hn hk q hq
  have hq' : 0 < q := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · have he : q * k / (n + q * k) = ((k:ℝ)+0)/((k:ℝ)+0+n/q) := by
      field_simp
      ring
    simpa only [add_zero] using interpolate hn hq (by simpa using hk') he
      (dblVol_pos n) (derivBMO k) (fun _ _ _ h => bmo_osc h)
  intro r hr hkr
  have hr' : 0 < r := by linarith
  have hp : 0 < (k:ℝ) + -(n:ℝ)/r := by
    rw [neg_div, ← sub_eq_add_neg]
    exact sub_pos.mpr ((div_lt_iff₀ hr').mpr (by linarith))
  have he : (q/r)/(n/(r*k-n)+q/r) =
      ((k:ℝ) + -(n:ℝ)/r) / ((k:ℝ) + -(n:ℝ)/r+n/q) := by
    have hd := sub_pos.mpr hkr
    have h1 : 0 < (n:ℝ)/(r*k-n)+q/r := by positivity
    have h2 : 0 < (k:ℝ) + -(n:ℝ)/r + n/q := add_pos hp (by positivity)
    rw [div_eq_div_iff h1.ne' h2.ne']
    field_simp
    ring
  simpa only [neg_div, ← sub_eq_add_neg] using interpolate hn hq hp he
    (lpFactor_pos n r) (fun D => eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume)
    (fun _ _ hw h => sob_osc hr hw h)

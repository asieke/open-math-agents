import OMAStatements.S_mo_114832

/-!
# Numerical stability for the quadrupole Radon inverse

Source: https://mathoverflow.net/questions/114832
Credit: @asieke. W. G. Hawkins (IJPAM 108, 2016) discusses the
equivalence of stable and unstable harmonic Radon inverses.

Writing I = ∫ F, J = exp(-2t) ∫ exp(2u) F(u) gives G = (3J-I)/2.
The hidden variable H = (I-J)/2 has H' = G+H. It can be calculated
in either direction. We control the backward recursion by contraction
and compute the exact discrepancy of the two discrete inverses.
The data for the sharpness example are exp(t) times the derivative of
t²(1-t)³ on the unit interval. A discrete primitive evaluates the
quadrature error for all sample sizes.
-/

open Set Filter Topology
open OMA.S_mo_114832

noncomputable section
namespace HarmonicRadon

variable {F G : ℝ → ℝ} {M t u h δ : ℝ} {D : ℕ → ℝ} {j m N : ℕ}

def integralF (F : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, F u

def damped (F : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-2*t) * integralF (fun u => Real.exp (2*u) * F u) t

def hidden (F : ℝ → ℝ) (t : ℝ) := (integralF F t - damped F t) / 2

lemma g_eq (F : ℝ → ℝ) (t : ℝ) :
    radon F t = (3 * damped F t - integralF F t) / 2 := by
  unfold radon damped integralF
  rw [mul_assoc]

lemma dIntegral (hc : Continuous F) (t : ℝ) :
    HasDerivAt (integralF F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma dDamped (hc : Continuous F) (t : ℝ) :
    HasDerivAt (damped F) (F t - 2 * damped F t) t := by
  have hi := dIntegral (F := fun u => Real.exp (2*u) * F u) (by fun_prop) t
  have he : HasDerivAt (fun x : ℝ => Real.exp (-2*x)) (Real.exp (-2*t)*(-2)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-2)).exp
  convert he.mul hi using 1 <;> try rfl
  unfold damped
  have h : Real.exp (-2*t) * Real.exp (2*t) = 1 := by
    rw [← Real.exp_add, show -2*t+2*t = 0 by ring, Real.exp_zero]
  linear_combination -F t * h

lemma dRadon (hc : Continuous F) (t : ℝ) :
    HasDerivAt (radon F) (F t - 3 * damped F t) t := by
  rw [show radon F = fun t => (3 * damped F t - integralF F t)/2 from funext (g_eq F)]
  convert (((dDamped hc t).const_mul 3).sub (dIntegral hc t)).div_const 2 using 1 <;> try rfl
  ring

lemma dHidden (hc : Continuous F) (t : ℝ) :
    HasDerivAt (hidden F) (hidden F t + radon F t) t := by
  convert ((dIntegral hc t).sub (dDamped hc t)).div_const 2 using 1 <;> try rfl
  rw [g_eq, hidden]
  ring

lemma factor (hc : Continuous F) (t : ℝ) :
    F t = deriv (radon F) t + 3 * radon F t + 3 * hidden F t := by
  rw [(dRadon hc t).deriv, g_eq, hidden]
  ring

lemma cancel (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma sweep_gap (h : ℝ) (D : ℕ → ℝ) (j m : ℕ) :
    sweep h D j m = Real.exp (j*h) * (moment h D j - moment h D (j+m)) := by
  induction m generalizing j with
  | zero => simp [sweep]
  | succ m ih =>
      rw [sweep, ih, show j+1+m = j+(m+1) by omega, ← mul_assoc, ← Real.exp_add,
        show -h+((j+1:ℕ):ℝ)*h = j*h by push_cast; ring]
      have hs : moment h D (j+1) = moment h D j + h * (Real.exp (-(j:ℝ)*h) * D j) := by
        rw [moment, moment, Finset.sum_range_succ, mul_add]
      rw [hs, neg_mul]
      linear_combination (h * D j) * cancel (j*h)

lemma gap (h : ℝ) (D : ℕ → ℝ) (j m : ℕ) :
    forward h D j - backward h D j m = 3 * Real.exp (j*h) * moment h D (j+m) := by
  rw [forward, backward, sweep_gap]
  ring

lemma dWeighted (hc : Continuous F) (a t : ℝ) :
    HasDerivAt (fun x => Real.exp (a-x) * hidden F x) (Real.exp (a-t) * radon F t) t := by
  have he := ((hasDerivAt_id' t).const_sub a).exp
  convert he.mul (dHidden hc t) using 1 <;> try rfl
  ring

lemma exact_integral (hc : Continuous F) (a b : ℝ) :
    (∫ u in a..b, Real.exp (-u) * radon F u) =
      Real.exp (-b) * hidden F b - Real.exp (-a) * hidden F a := by
  have hg : Continuous (radon F) := continuous_iff_continuousAt.mpr
    (fun t => (dRadon hc t).continuousAt)
  have hd (t : ℝ) : HasDerivAt (fun x => Real.exp (-x) * hidden F x)
      (Real.exp (-t) * radon F t) t := by simpa using dWeighted hc 0 t
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun u => Real.exp (-u) * radon F u) by fun_prop).intervalIntegrable _ _)

lemma hidden_bound (hr : regular F M) (ht : 0 ≤ t) : |hidden F t| ≤ 2*M := by
  obtain ⟨hf, hg, hd⟩ := hr.2.2.1 t ht
  rw [abs_le] at hf hg hd ⊢
  have h := factor hr.2.1 t
  constructor <;> linarith

lemma exact_left (hc : Continuous F) (t : ℝ) : exactLeft (radon F) t = F t := by
  have h0 : hidden F 0 = 0 := by simp [hidden, damped, integralF]
  rw [exactLeft, exact_integral hc, h0, mul_zero, sub_zero, mul_assoc 3,
    ← mul_assoc (Real.exp t), cancel, one_mul]
  exact (factor hc t).symm

lemma exact_right (hr : regular F M) (t : ℝ) :
    Tendsto (exactRight (radon F) t) atTop (𝓝 (F t)) := by
  have hlim : Tendsto (fun b => Real.exp (-b) * hidden F b) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simp only [Function.comp_def]
    have hb : Tendsto (fun b => Real.exp (-b) * (2*M)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (2*M)
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hb
    filter_upwards [eventually_ge_atTop 0] with b hb
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hidden_bound hr hb) (Real.exp_pos _).le
  have h := (tendsto_const_nhds (x := F t) (f := atTop)).sub (hlim.const_mul (3*Real.exp t))
  rw [mul_zero, sub_zero] at h
  refine h.congr (fun b => ?_)
  rw [exactRight, exact_integral hr.2.1, factor hr.2.1 t]
  linear_combination -3 * hidden F t * cancel t

lemma secant {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (ht : t < u) :
    ∃ c ∈ Ioo t u, f u - f t = g c * (u-t) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f g ht
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  exact ⟨c, hc, ((eq_div_iff (sub_pos.mpr ht).ne').mp h).symm⟩

lemma g_lip (hr : regular F M) (ht : 0 ≤ t) (htu : t < u) :
    |radon F u - radon F t| ≤ M*(u-t) := by
  obtain ⟨c, hc, h⟩ := secant (f := radon F) (g := deriv (radon F))
    (fun x => (dRadon hr.2.1 x).differentiableAt.hasDerivAt) htu
  rw [h, abs_mul, abs_of_pos (sub_pos.mpr htu)]
  exact mul_le_mul_of_nonneg_right (hr.2.2.1 c (ht.trans hc.1.le)).2.2 (sub_nonneg.mpr htu.le)

lemma weighted_lip (hr : regular F M) (ht : 0 ≤ t) (hu : u ∈ Ioo t (t+h)) :
    |Real.exp (t-u)*radon F u - radon F t| ≤ 2*M*h := by
  have h1 : |Real.exp (t-u)-1| ≤ u-t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu.1.le)))]
    linarith [Real.add_one_le_exp (t-u)]
  have h2 := mul_le_mul h1 (hr.2.2.1 u (ht.trans hu.1.le)).2.1 (abs_nonneg _)
    (sub_nonneg.mpr hu.1.le)
  rw [show Real.exp (t-u)*radon F u - radon F t =
    (Real.exp (t-u)-1)*radon F u + (radon F u - radon F t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [g_lip hr ht hu.1, mul_le_mul_of_nonneg_left hu.2.le hr.1.le]

lemma local_hidden (hr : regular F M) (ht : 0 ≤ t) (hh : 0 < h) :
    |Real.exp (-h)*hidden F (t+h) - hidden F t - h*radon F t| ≤ 2*M*h^2 := by
  obtain ⟨c, hc, hd⟩ := secant (dWeighted hr.2.1 t) (show t < t+h by linarith)
  simp only [sub_self, Real.exp_zero, one_mul, add_sub_cancel_left,
    show t-(t+h) = -h by ring] at hd
  rw [hd, mul_comm _ h, ← mul_sub, abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (weighted_lip hr ht hc) hh.le).trans_eq (by ring)

lemma contraction (hh : 0 < h) (hh' : h ≤ 1) : Real.exp (-h) ≤ 1 - h/2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp h)
    (show 0 ≤ 1-h/2 by linarith), mul_le_mul_of_nonneg_left hh' hh.le]

lemma grid_step (j : ℕ) (h : ℝ) : (↑(j+1) : ℝ) * h = j*h + h := by
  push_cast
  ring

lemma sweep_bound (hr : regular F M) (hh : 0 < h) (hh' : h ≤ 1) (hδ : 0 ≤ δ)
    (hD : ∀ i, j ≤ i → i ≤ j+m+1 → |D i - radon F (i*h)| ≤ δ) :
    |sweep h D j m - hidden F (j*h)| ≤
      2*M*Real.exp (-(m:ℝ)*h) + (4*M*h + 2*δ) := by
  have hM := hr.1
  induction m generalizing j with
  | zero =>
      simp only [sweep, zero_sub, abs_neg, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
        mul_one]
      exact (hidden_bound hr (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  | succ m ih =>
      have hnext := ih (j := j+1) (fun i hi hi' => hD i (by omega) (by omega))
      rw [grid_step] at hnext
      have hloc := local_hidden hr (show 0 ≤ (j:ℝ)*h by positivity) hh
      have hj := hD j le_rfl (by omega)
      have he := (Real.exp_pos (-h)).le
      have hq := mul_le_mul_of_nonneg_right (contraction hh hh')
        (show 0 ≤ 4*M*h + 2*δ by positivity)
      rw [sweep, show -(↑(m+1) : ℝ) * h = -h + -(m:ℝ)*h by push_cast; ring, Real.exp_add]
      rw [abs_le] at hnext hloc hj ⊢
      constructor <;> linarith only [hloc, hq, mul_le_mul_of_nonneg_left hnext.1 he,
        mul_le_mul_of_nonneg_left hnext.2 he,
        mul_le_mul_of_nonneg_left hj.1 hh.le, mul_le_mul_of_nonneg_left hj.2 hh.le]

lemma slope_bound (hr : regular F M) (ht : 0 ≤ t) (hh : 0 < h) :
    |(radon F (t+h) - radon F t) / h - deriv (radon F) t| ≤ M*h := by
  obtain ⟨c, hc, he⟩ := secant (f := radon F) (g := deriv (radon F))
    (fun x => (dRadon hr.2.1 x).differentiableAt.hasDerivAt) (show t < t+h by linarith)
  rw [he, add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']
  exact (hr.2.2.2 t ht c hc.1.le).trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) hr.1.le)

lemma backward_bound (hr : regular F M) (hh : 0 < h) (hh' : h ≤ 1) (hδ : 0 ≤ δ)
    (hD : ∀ i, j ≤ i → i ≤ j+m+1 → |D i - radon F (i*h)| ≤ δ) :
    |backward h D j m - F (j*h)| ≤ 13 * (M * (h + Real.exp (-(m:ℝ)*h)) + δ/h) := by
  have hs := sweep_bound hr hh hh' hδ hD
  have hg := slope_bound hr (show 0 ≤ (j:ℝ)*h by positivity) hh
  have h0 := hD j le_rfl (by omega)
  have h1 := hD (j+1) (by omega) (by omega)
  rw [grid_step] at h1
  have hnoise : |(D (j+1) - D j)/h - (radon F (j*h+h) - radon F (j*h))/h| ≤ 2*(δ/h) := by
    rw [← sub_div, abs_div, abs_of_pos hh, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hh.le
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith
  have hδ' : δ ≤ δ/h := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right hδ hh')
  have hM := hr.1
  have hm : 0 ≤ M*Real.exp (-(m:ℝ)*h) := by positivity
  rw [backward, localTerm, factor hr.2.1 (j*h)]
  rw [abs_le] at hnoise h0 hg hs ⊢
  constructor <;> linarith

def clip (f : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 1 then f x else 0

def q (x : ℝ) := x^2*(1-x)^3

def p (x : ℝ) := 2*x - 9*x^2 + 12*x^3 - 5*x^4

def r (x : ℝ) := 2 - 18*x + 36*x^2 - 20*x^3

def input (x : ℝ) := Real.exp x * (r x + 4 * p x + 3 * q x)

def signal := clip input

def slope (x : ℝ) := Real.exp x * (r x + p x)

lemma dq (x : ℝ) : HasDerivAt q (p x) x := by
  unfold q p
  convert ((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).const_sub 1).pow 3) using 1 <;>
    first | rfl | (simp only [Pi.pow_apply]; ring)

lemma dp (x : ℝ) : HasDerivAt p (r x) x := by
  have h := hasDerivAt_id' x
  unfold p r
  convert (((h.const_mul 2).sub ((h.pow 2).const_mul 9)).add
    ((h.pow 3).const_mul 12)).sub ((h.pow 4).const_mul 5) using 1 <;> first | rfl | ring

lemma clip_cont (hc : Continuous F) (h1 : F 1 = 0) : Continuous (clip F) := by
  exact continuous_if_le continuous_id' continuous_const hc.continuousOn continuousOn_const
    (fun x hx => by change x = 1 at hx; subst x; exact h1)

lemma signal_cont : Continuous signal :=
  clip_cont (by unfold input r p q; fun_prop) (by norm_num [input, r, p, q])

lemma signal_end (ht : 1 ≤ t) : signal t = 0 := by
  rcases ht.eq_or_lt with h|h
  · subst t
    norm_num [signal, clip, input, r, p, q]
  · simp [signal, clip, not_le.mpr h]

lemma dclip {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : f 1 = 0) (hg : g 1 = 0) (t : ℝ) : HasDerivAt (clip f) (clip g t) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [clip, if_pos ht.le]
    apply (hd t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with x hx
    exact if_pos (le_of_lt hx)
  · have hl : HasDerivWithinAt (clip f) (g 1) (Iic 1) 1 :=
      (hd 1).hasDerivWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
    have hr : HasDerivWithinAt (clip f) (0:ℝ) (Ici 1) 1 := by
      refine (hasDerivAt_const (1:ℝ) (0:ℝ)).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        rcases (show 1 ≤ x from hx).eq_or_lt with h|h
        · subst x; simp [clip, hf]
        · simp [clip, not_le.mpr h]
      · simp [clip, hf]
    rw [hg] at hl
    have hu := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [clip, hg] using hu
  · rw [show clip g t = 0 by simp [clip, not_le.mpr ht]]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    exact if_neg (not_le.mpr hx)

lemma plain_signal (t : ℝ) :
    integralF signal t = clip (fun u => Real.exp u * (p u + 3*q u)) t := by
  have hd (x : ℝ) : HasDerivAt (fun u => Real.exp u * (p u + 3*q u)) (input x) x := by
    convert (Real.hasDerivAt_exp x).mul ((dp x).add ((dq x).const_mul 3)) using 1 <;> try rfl
    simp only [input, Pi.add_apply]
    ring
  have d := dclip hd (by norm_num [p,q]) (by norm_num [input,p,q,r])
  rw [integralF, signal, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) (signal_cont.intervalIntegrable _ _)]
  simp [clip, p, q]

lemma damped_signal (t : ℝ) :
    damped signal t = clip (fun u => Real.exp u * (p u + q u)) t := by
  let w := fun x : ℝ => Real.exp (2*x) * input x
  have hd (x : ℝ) : HasDerivAt (fun u => Real.exp (3*u) * (p u + q u)) (w x) x := by
    convert (((hasDerivAt_id' x).const_mul 3).exp).mul ((dp x).add (dq x)) using 1 <;> try rfl
    dsimp [w, input]
    rw [← mul_assoc, ← Real.exp_add, show 2*x + x = 3*x by ring]
    ring
  have d := dclip hd (by norm_num [p,q]) (by norm_num [w,input,p,q,r])
  have he : (fun u => Real.exp (2*u) * signal u) = clip w := by
    ext x
    simp [signal, clip, w, mul_ite]
  have hc : Continuous (clip w) := by rw [← he]; have := signal_cont; fun_prop
  rw [damped, he, integralF, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) (hc.intervalIntegrable _ _)]
  simp only [clip, if_pos zero_le_one, show p 0 = 0 by norm_num [p], show q 0 = 0 by norm_num [q],
    add_zero, mul_zero, sub_zero]
  split
  · rw [← mul_assoc, ← Real.exp_add, show -2*t + 3*t = t by ring]
  · rw [mul_zero]

lemma data (t : ℝ) : radon signal t = clip (fun u => Real.exp u * p u) t := by
  rw [g_eq, plain_signal, damped_signal]
  unfold clip
  split <;> ring

lemma data_deriv (t : ℝ) : deriv (radon signal) t = clip slope t := by
  rw [(dRadon signal_cont t).deriv, damped_signal]
  unfold signal clip input slope
  split <;> ring

lemma interval_bound (hc : Continuous F) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |clip F t| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx => ?_⟩
  by_cases hx' : x ≤ 1
  · rw [clip, if_pos hx', ← Real.norm_eq_abs]
    exact (hC _ ⟨hx,hx'⟩).trans (le_max_left _ _)
  · simp [clip, hx']

lemma clip_lip (hd : Differentiable ℝ F) (he : F 1 = 0)
    (hM : 0 < M) (hb : ∀ t, 0 ≤ t → |clip (deriv F) t| ≤ M)
    (ht : 0 ≤ t) (hu : t ≤ u) : |clip F u - clip F t| ≤ M*(u-t) := by
  have hi (y : ℝ) (hy : t ≤ y) (hy' : y ≤ 1) : |F y - F t| ≤ M*(y-t) := by
    rcases hy.eq_or_lt with rfl|hy
    · simp
    obtain ⟨c,hc,h⟩ := secant (f := F) (g := deriv F) (fun x => (hd x).hasDerivAt) hy
    have hb' := hb c (ht.trans hc.1.le)
    rw [clip, if_pos (hc.2.le.trans hy')] at hb'
    rw [h, abs_mul, abs_of_pos (sub_pos.mpr hy)]
    exact mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hy.le)
  by_cases h : u ≤ 1
  · simp only [clip, if_pos h, if_pos (hu.trans h)]
    exact hi u hu h
  rw [clip, if_neg h, clip]
  split
  next ht' =>
    rw [← he]
    exact (hi 1 ht' le_rfl).trans (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  next => simp [mul_nonneg hM.le (sub_nonneg.mpr hu)]

lemma regular_signal : ∃ M, regular signal M := by
  have hF : Continuous input := by unfold input r p q; fun_prop
  have hG : Continuous (fun u => Real.exp u * p u) := by unfold p; fun_prop
  have hd : ContDiff ℝ 1 slope := by unfold slope p r; fun_prop
  obtain ⟨A,hA,hf⟩ := interval_bound hF
  obtain ⟨B,hB,hg⟩ := interval_bound hG
  obtain ⟨C,hC,hc⟩ := interval_bound hd.continuous
  obtain ⟨L,hL,hl⟩ := interval_bound (hd.continuous_deriv le_rfl)
  refine ⟨A+B+C+L, by positivity, signal_cont, ?_, ?_⟩
  · intro t ht
    rw [data, data_deriv, signal]
    exact ⟨(hf t ht).trans (by linarith), (hg t ht).trans (by linarith),
      (hc t ht).trans (by linarith)⟩
  · intro t ht u hu
    rw [data_deriv, data_deriv]
    exact (clip_lip (hd.differentiable one_ne_zero) (by norm_num [slope, r, p]) hL hl ht hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hu))

def discrete (h t : ℝ) : ℝ :=
  q t - h/2 * p t + h^2/12 * r t - h^4/720 * (72-120*t)

lemma discrete_step (h t : ℝ) : discrete h (t+h) - discrete h t = h * p t := by
  unfold discrete p q r
  ring

lemma mesh_pos (hN : 0 < N) : 0 < mesh N := by unfold mesh; positivity

lemma mesh_one (hN : 0 < N) : N * mesh N = 1 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [mesh, one_div, mul_inv_cancel₀ hn]

lemma samples_end (hN : 0 < N) (hj : N ≤ j) : samples signal N j = 0 := by
  have ht : 1 ≤ j * mesh N := by
    rw [← mesh_one hN]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (mesh_pos hN).le
  rw [samples, data, clip]
  split
  next h => rw [le_antisymm h ht]; norm_num [p]
  next => rfl

lemma upto (hN : 0 < N) (hj : j ≤ N) :
    moment (mesh N) (samples signal N) j =
      discrete (mesh N) (j*mesh N) - discrete (mesh N) 0 := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
      have ht : j * mesh N ≤ 1 := by
        rw [← mesh_one hN]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (mesh_pos hN).le
      have step : moment (mesh N) (samples signal N) (j+1) =
          moment (mesh N) (samples signal N) j + mesh N * p (j*mesh N) := by
        rw [moment, moment, Finset.sum_range_succ, mul_add, samples, data, clip, if_pos ht,
          ← mul_assoc (Real.exp _), neg_mul, mul_comm (Real.exp (-_)), cancel, one_mul]
      rw [step, ih (by omega), grid_step, ← discrete_step]
      ring

lemma moment_end (hN : 0 < N) (hj : N ≤ j) :
    moment (mesh N) (samples signal N) j = -(1 - (mesh N)^2) * (mesh N)^2 / 6 := by
  induction j, hj using Nat.le_induction with
  | base =>
      rw [upto hN le_rfl, mesh_one hN]
      unfold discrete p q r
      ring
  | succ j hj ih =>
      rw [moment, Finset.sum_range_succ, samples_end hN hj, mul_zero, add_zero]
      exact ih

lemma tail (hN : 0 < N) (hj : N ≤ j) :
    (∀ m, backward (mesh N) (samples signal N) j m = 0) ∧
    forward (mesh N) (samples signal N) j =
      -(Real.exp (j * mesh N) * (1 - (mesh N)^2) * (mesh N)^2 / 2) := by
  have hloc : localTerm (mesh N) (samples signal N) j = 0 := by
    simp [localTerm, samples_end hN hj, samples_end hN (show N ≤ j+1 by omega)]
  constructor
  · intro m
    rw [backward, hloc, sweep_gap, moment_end hN hj, moment_end hN (show N ≤ j+m by omega)]
    ring
  · rw [forward, hloc, moment_end hN hj]
    ring

lemma mesh_le (hN : 0 < N) : mesh N ≤ 1 := by
  rw [mesh]
  exact one_div_le_one_div_of_le one_pos (by exact_mod_cast hN : (1:ℝ) ≤ N) |>.trans_eq
    (one_div_one)

lemma back_sample (hr : regular signal M) (hN : 0 < N) (j : ℕ) :
    |backward (mesh N) (samples signal N) j (N^2) - signal (j*mesh N)| ≤
      13 * (M * (mesh N + Real.exp (-(N:ℝ)))) := by
  have he : -(↑(N^2) : ℝ)*mesh N = -(N:ℝ) := by
    rw [Nat.cast_pow, neg_mul, sq, mul_assoc, mesh_one hN, mul_one]
  have h := backward_bound (D := samples signal N) (j := j) (m := N^2)
    hr (mesh_pos hN) (mesh_le hN) (le_rfl : (0:ℝ) ≤ 0) (fun i _ _ => by simp [samples])
  simpa only [he, zero_div, add_zero] using h

lemma front_sample (hr : regular signal M) (hN : 0 < N) (hJ : j ≤ m) :
    |forward (mesh N) (samples signal N) j - signal (j*mesh N)| ≤
      13 * (M * (mesh N + Real.exp (-(N:ℝ)))) + Real.exp (m * mesh N) * (mesh N)^2 := by
  have hbig : N ≤ j+N^2 := by
    have : N ≤ N^2 := Nat.le_self_pow (by decide) _
    omega
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hJ : (j:ℝ) ≤ m) (mesh_pos hN).le)
  have hp : 0 ≤ 1 - (mesh N)^2 := sub_nonneg.mpr (pow_le_one₀ (mesh_pos hN).le (mesh_le hN))
  refine (abs_sub_le _ (backward (mesh N) (samples signal N) j (N^2)) _).trans ?_
  rw [add_comm]
  refine add_le_add (back_sample hr hN j) ?_
  rw [gap, moment_end hN hbig, show 3 * Real.exp (j*mesh N) *
      (-(1 - (mesh N)^2) * (mesh N)^2 / 6) =
      -(Real.exp (j*mesh N) * ((1 - (mesh N)^2) / 2) * (mesh N)^2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (Real.exp_pos _).le (by nlinarith [sq_nonneg (mesh N)])).trans he)
    (sq_nonneg _)

lemma threshold (hr : regular signal M) (J : ℕ → ℕ) (hJ : ∀ N, N ≤ J N) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ J N →
      |forward (mesh N) (samples signal N) j - signal (j * mesh N)| < ε) ↔
    Tendsto (fun N => Real.exp (J N * mesh N) * (mesh N)^2) atTop (𝓝 0) := by
  have hm : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  constructor
  · intro h
    have hlast : Tendsto (fun N => forward (mesh N) (samples signal N) (J N)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
      filter_upwards [eventually_gt_atTop 0, h ε hε] with N hN hu
      have ht : 1 ≤ (J N:ℝ) * mesh N := by
        rw [← mesh_one hN]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hJ N)) (mesh_pos hN).le
      simpa only [Real.dist_eq, signal_end ht] using hu (J N) le_rfl
    have hd : Tendsto (fun N => -(1 - (mesh N)^2)/2) atTop (𝓝 (-(1:ℝ)/2)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hm.pow 2)).neg.div_const 2
    have hdiv := hlast.div hd (by norm_num)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hm.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with N hN hlt
    have hp : 0 < 1 - (mesh N)^2 := sub_pos.mpr
      (pow_lt_one₀ (mesh_pos hN).le hlt (by decide))
    simp only [Pi.div_apply, (tail hN (hJ N)).2]
    field_simp
  · intro h ε hε
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu : Tendsto (fun N => 13 * (M * (mesh N + Real.exp (-(N:ℝ)))) +
        Real.exp (J N * mesh N) * (mesh N)^2) atTop (𝓝 0) := by
      simpa using (((hm.add he).const_mul M).const_mul 13).add h
    filter_upwards [eventually_gt_atTop 0, hu.eventually (gt_mem_nhds hε)] with N hN hu
    exact fun j hj => (front_sample hr hN hj).trans_lt hu


end HarmonicRadon
end

open HarmonicRadon

theorem OMA.solution : type_of% @OMA.S_mo_114832.main := by
  obtain ⟨M,hr⟩ := regular_signal
  refine ⟨fun F B hF => ⟨fun t _ => ⟨exact_left hF.2.1 t, exact_right hF t⟩,
    fun _ _ hh hh' hδ _ _ _ hD => backward_bound hF hh hh' hδ hD⟩, gap,
    signal, M, hr, ?_, fun _ ht => signal_end ht, fun t _ => data t,
    fun _ _ hN hj => tail hN hj, threshold hr⟩
  norm_num [signal, clip, input, p, q, r]

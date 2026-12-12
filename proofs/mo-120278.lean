import OMAStatements.S_mo_120278

/-!
# Parameter-uniform bounds from a compact family of annular multipliers

Source: https://mathoverflow.net/questions/120278
Credit: @asieke. See F. John, Plane Waves and Spherical Means, for
background cited on MO. Fourier integration by parts uses the Mathlib
estimate for iterated Fréchet derivatives of Fourier transforms.

Compactify frequency and parameter together. At radius R, the variables
are s = 1/R and a = R^m/(R^m + |l| - L). After the size factor has been
removed the denominator is smooth even at a = 0. The only possible
degeneracy is at a = 1, s = 0 and the spatial origin, where the annular
amplitude vanishes on a neighborhood. All partial derivatives in the
frequency variable are therefore controlled on a fixed compact set.
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform ContDiff RealInnerProductSpace
open OMA.S_mo_120278
noncomputable section
namespace EllipticKernel

variable {d m p n j : ℕ} {L l R : ℝ} {P χ ψ : V d → ℝ} {Q : ℝ × V d → ℝ} {x : V d}

abbrev Param := ℝ × ℝ × ℝ

structure Family (s : Set Param) (F : Param → V d → ℂ) : Prop where
  compact : IsCompact s
  smooth : ∀ z : Param × V d, z.1 ∈ s → ContDiffAt ℝ ∞ (Function.uncurry F) z
  zero : ∀ b ∈ s, ∀ y, 2 ≤ ‖y‖ → F b y = 0

variable {s : Set Param} {F : Param → V d → ℂ} {b : Param}

lemma Family.slice (h : Family s F) (hb : b ∈ s) : ContDiff ℝ ∞ (F b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (h.smooth (b,x) hb).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma Family.joint (h : Family s F) (i : ℕ) (z : Param × V d) (hz : z.1 ∈ s) :
    ContDiffAt ℝ ∞ (fun w : Param × V d => iteratedFDeriv ℝ i (F w.1) w.2) z := by
  induction i generalizing z with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (h.smooth z hz).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ (V d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  | succ i ih =>
    have e : ContDiffAt ℝ ∞ (Function.uncurry
        (fun w : Param × V d => iteratedFDeriv ℝ i (F w.1))) (z,z.2) := by
      let g : (Param × V d) × V d → Param × V d := fun a => (a.1.1,a.2)
      exact (ih (g (z,z.2)) hz).comp (z,z.2) (show ContDiffAt ℝ ∞ g _ by unfold g; fun_prop)
    have w := ContDiffAt.fderiv (f := fun a : Param × V d => iteratedFDeriv ℝ i (F a.1))
      (g := Prod.snd) e (contDiffAt_snd (n := ∞)) (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact w.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => V d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma Family.supp (h : Family s F) (hb : b ∈ s) :
    tsupport (F b) ⊆ Metric.closedBall (0:V d) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun g => hx (h.zero b hb x g.le)

lemma Family.L1 (h : Family s F) (i : ℕ) :
    ∃ C : ℝ, ∀ b ∈ s, (∫ y, ‖iteratedFDeriv ℝ i (F b) y‖) ≤ C := by
  let B := Metric.closedBall (0:V d) 2
  have c : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := (h.compact.prod c).exists_bound_of_continuousOn
    (f := fun z => iteratedFDeriv ℝ i (F z.1) z.2)
    (fun z hz => (h.joint i z hz.1).continuousAt.continuousWithinAt)
  have k : Integrable (B.indicator (fun _ => M)) volume :=
    (integrableOn_const c.measure_lt_top.ne).integrable_indicator c.measurableSet
  refine ⟨_,fun b hb => integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    norm_nonneg _) k (Eventually.of_forall fun x => ?_)⟩
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hM (b,x) ⟨hb,hx⟩
  · have e : iteratedFDeriv ℝ i (F b) x = 0 := by
      by_contra w
      exact hx (h.supp hb (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := F b) i (subset_closure w)))
    simp only [indicator_of_notMem hx,e,norm_zero,le_refl]

lemma Family.integrable (h : Family s F) (hb : b ∈ s) (k i : ℕ) :
    Integrable (fun y => ‖y‖^k * ‖iteratedFDeriv ℝ i (F b) y‖) := by
  have c := (h.slice hb).continuous_iteratedFDeriv (m := i) (by exact_mod_cast (le_top : (i : ENat) ≤ ⊤))
  have a : HasCompactSupport (F b) := (isCompact_closedBall (0:V d) 2).of_isClosed_subset
    (isClosed_tsupport _) (h.supp hb)
  exact ((continuous_norm.pow k).mul c.norm).integrable_of_hasCompactSupport
    ((a.iteratedFDeriv (𝕜 := ℝ) i).norm.mul_left)

lemma Family.moment {s : Set Param} {F : Param → V d → ℂ}
    (h : Family s F) (n : ℕ) :
    ∃ C : ℝ, ∀ b ∈ s, ∀ w, ‖w‖^n * ‖𝓕 (F b) w‖ ≤ C := by
  choose B hB using h.L1
  refine ⟨(2:ℝ)^n * ∑ i ∈ Finset.range (n+1), B i, ?_⟩
  intro b hb w
  have g := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤)
    (h.slice hb) (fun k i _ _ => h.integrable hb k i)
    (k := 0) (n := n) (by simp) le_top w
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, zero_add, pow_zero,
    one_mul, Finset.range_one, Finset.sum_product, Finset.sum_singleton] at g
  exact g.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => hB i b hb)) (by positivity))

lemma Family.decay {s : Set Param} {F : Param → V d → ℂ}
    (h : Family s F) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ s, ∀ w, ‖𝓕 (F b) w‖ ≤ C / (max 1 ‖w‖)^n := by
  obtain ⟨B,hB⟩ := h.moment 0
  obtain ⟨A,hA⟩ := h.moment n
  refine ⟨1+|A|+|B|, by positivity,fun b hb w => ?_⟩
  rcases le_total 1 ‖w‖ with e|e
  · rw [max_eq_right e,le_div_iff₀ (pow_pos (zero_lt_one.trans_le e) _),mul_comm]
    linarith [hA b hb w,le_abs_self A,abs_nonneg B]
  · rw [max_eq_left e, one_pow, div_one]
    have k := hB b hb w
    rw [pow_zero, one_mul] at k
    linarith [le_abs_self B,abs_nonneg A]

lemma transformScale (g : V d → ℂ) (hR : 0 < R) (c : ℝ) (x : V d) :
    𝓕 (fun ξ => (c:ℂ) * g (R⁻¹ • ξ)) (-x) =
      (↑(R^d * c) : ℂ) * 𝓕 g (R • (-x)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  let f (ξ : V d) := Real.fourierChar (-inner ℝ ξ (R • (-x))) • g ξ
  have e (ξ : V d) : Real.fourierChar (-inner ℝ ξ (-x)) • ((c:ℂ) * g (R⁻¹ • ξ)) =
      (c:ℂ) * f (R⁻¹ • ξ) := by
    have a : inner ℝ (R⁻¹ • ξ) (R • (-x)) = inner ℝ ξ (-x) := by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hR.ne']
    unfold f
    rw [a]
    simp [Circle.smul_def, mul_left_comm]
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le,
    finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_mul]
  change _ = _ * ∫ ξ, f ξ
  ring

structure Symbol (P : V d → ℝ) (Q : ℝ × V d → ℝ) (m : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ Q
  hom : ∀ s : ℝ, 0 < s → ∀ y : V d, Q (s,y) = s^m * P (s⁻¹ • y)
  top : ∀ y, y ≠ 0 → Q (0,y) ≠ 0

structure Window (T : Set ℝ) (ψ : V d → ℝ) : Prop where
  compact : IsCompact T
  nn : ∀ t ∈ T, 0 ≤ t
  smooth : ContDiff ℝ ∞ ψ
  off : ∀ y, 2 ≤ ‖y‖ → ψ y = 0
  low : 0 ∈ T → ∀ y, ‖y‖ < 1/2 → ψ y = 0

def params (T : Set ℝ) : Set Param := ({-1,1} : Set ℝ) ×ˢ (Icc 0 1 ×ˢ T)

def normal (Q : ℝ × V d → ℝ) (m : ℕ) (L : ℝ) (b : Param) (y : V d) : ℂ :=
  ↑(b.1 * (1 - b.2.1 + b.2.1 * L * b.2.2^m)) - Complex.I * ↑(b.2.1 * Q (b.2.2,y))

def compactForm (Q : ℝ × V d → ℝ) (m p : ℕ) (L : ℝ) (ψ : V d → ℝ)
    (b : Param) (y : V d) : ℂ := (ψ y : ℂ) / (normal Q m L b y)^p

variable {T : Set ℝ}

lemma singular (h : Symbol P Q m) (hL : 0 < L) (w : Window T ψ)
    {b : Param} (hb : b ∈ params T) {y : V d} (e : normal Q m L b y = 0) :
    b.2.2 = 0 ∧ y = 0 := by
  have parts (a c : ℝ) (hc : (a:ℂ)-Complex.I*c = 0) : a = 0 ∧ c = 0 := by
    have re := congrArg Complex.re hc
    have im := congrArg Complex.im hc
    simpa using And.intro re im
  obtain ⟨re,im⟩ := parts _ _ e
  rw [mul_eq_zero] at re
  have u : b.1 ≠ 0 := by
    rcases hb.1 with l | l
    · rw [l]; norm_num
    · have : b.1 = 1 := l
      rw [this]; norm_num
  have f : 1 - b.2.1 + b.2.1 * L * b.2.2^m = 0 := re.resolve_left u
  have nn := w.nn _ hb.2.2
  have a : b.2.1 = 1 := by
    have p : 0 ≤ b.2.1 := hb.2.1.1
    have q : b.2.1 ≤ 1 := hb.2.1.2
    linarith [show 0 ≤ b.2.1 * L * b.2.2^m by positivity]
  rw [a, sub_self, zero_add, one_mul] at f
  have c : b.2.2 = 0 := by
    by_contra h0
    exact mul_ne_zero hL.ne' (pow_ne_zero _ h0) f
  refine ⟨c,?_⟩
  by_contra hy
  simp [a,c,h.top y hy] at im

lemma family (h : Symbol P Q m) (hL : 0 < L) (w : Window T ψ) (p : ℕ) :
    Family (params T) (compactForm Q m p L ψ) := by
  refine ⟨(Set.Finite.insert (-1:ℝ) (finite_singleton 1)).isCompact.prod
    (isCompact_Icc.prod w.compact),?_,?_⟩
  · intro z hz
    by_cases e : normal Q m L z.1 z.2 = 0
    · obtain ⟨c,y⟩ := singular h hL w hz e
      have ht : 0 ∈ T := c ▸ hz.2.2
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      have g : ‖z.2‖ < 1/2 := by rw [y]; norm_num
      filter_upwards [(continuous_snd.norm.continuousAt (x := z)).eventually
        (gt_mem_nhds g)] with u hu
      simp [Function.uncurry,compactForm,w.low ht _ hu]
    · have a := h.smooth
      have c := w.smooth
      have ofr : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
      change ContDiffAt ℝ ∞ (fun u : Param × V d => (ψ u.2 : ℂ) /
        normal Q m L u.1 u.2 ^ p) z
      have de : ContDiffAt ℝ ∞ (fun u : Param × V d => normal Q m L u.1 u.2 ^ p) z := by
        unfold normal
        fun_prop
      simp only [div_eq_mul_inv]
      exact ContDiffAt.mul (by fun_prop) (de.inv (pow_ne_zero p e))
  · intro b hb y hy
    simp [compactForm,w.off y hy]

def total (m : ℕ) (L l R : ℝ) := R^m + (|l|-L)
def sgn (l : ℝ) := if l < 0 then (-1:ℝ) else 1
def pack (m : ℕ) (L l R : ℝ) : Param := (sgn l, R^m / total m L l R, R⁻¹)

lemma totalPos (hl : L ≤ |l|) (hr : 0 < R) (m : ℕ) : 0 < total m L l R :=
  add_pos_of_pos_of_nonneg (pow_pos hr _) (sub_nonneg.mpr hl)

lemma packMem {T : Set ℝ} (hl : L ≤ |l|) (hr : 0 < R) (ht : R⁻¹ ∈ T) (m : ℕ) :
    pack m L l R ∈ params T := by
  have p := totalPos hl hr m
  refine ⟨?_,⟨div_nonneg (by positivity) p.le,
    (div_le_one p).mpr (le_add_of_nonneg_right (sub_nonneg.mpr hl))⟩,ht⟩
  simp only [pack, sgn]
  split <;> simp

lemma normalEq (h : Symbol P Q m) (hl : L ≤ |l|) (hr : 0 < R) (ξ : V d) :
    normal Q m L (pack m L l R) (R⁻¹ • ξ) =
      ((l:ℂ)-Complex.I * P ξ) / ↑(total m L l R) := by
  have p := totalPos hl hr m
  have e : sgn l * |l| = l := by
    unfold sgn
    split
    next h => rw [abs_of_neg h]; ring
    next h => rw [abs_of_nonneg (not_lt.mp h)]; ring
  have b : sgn l * (1 - R^m / total m L l R +
      R^m / total m L l R * L * (R⁻¹)^m) = l / total m L l R := by
    rw [inv_pow]
    field_simp
    unfold total
    linarith only [e]
  have c : R^m / total m L l R * Q (R⁻¹, R⁻¹ • ξ) = P ξ / total m L l R := by
    rw [h.hom _ (inv_pos.mpr hr), inv_inv, smul_inv_smul₀ hr.ne', inv_pow]
    field_simp
  simp only [normal, pack, b, c, Complex.ofReal_div]
  ring

def mult (P ψ : V d → ℝ) (p : ℕ) (l R : ℝ) (ξ : V d) :=
  (ψ (R⁻¹ • ξ) : ℂ) / ((l:ℂ) - Complex.I * P ξ)^p

lemma multEq (h : Symbol P Q m) (hl : L ≤ |l|) (hr : 0 < R) (ψ : V d → ℝ) (p : ℕ) :
    mult P ψ p l R = fun ξ =>
      (↑((total m L l R ^ p)⁻¹) : ℂ) *
        compactForm Q m p L ψ (pack m L l R) (R⁻¹ • ξ) := by
  ext ξ
  have e : (↑(total m L l R) : ℂ) ≠ 0 := by exact_mod_cast (totalPos hl hr m).ne'
  rw [mult, compactForm, normalEq h hl hr, div_pow, Complex.ofReal_inv, Complex.ofReal_pow,
    div_div_eq_mul_div]
  rw [← mul_div_assoc, mul_comm _ ((_ : ℂ) * _), mul_assoc, mul_inv_cancel₀ (pow_ne_zero p e),
    mul_one]

lemma multBound {T : Set ℝ} (h : Symbol P Q m) (hL : 0 < L) (w : Window T ψ) (p n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, L ≤ |l| → ∀ j : ℕ, ((2:ℝ)^j)⁻¹ ∈ T →
      ∀ x, ‖𝓕 (mult P ψ p l (2^j)) (-x)‖ ≤ C * major d m p n L l ‖x‖ j := by
  obtain ⟨C,hc,g⟩ := (family h hL w p).decay n
  refine ⟨C,hc,fun l hl j ht x => ?_⟩
  let R := (2:ℝ)^j
  have hr : 0 < R := by unfold R; positivity
  have hp := totalPos hl hr m
  have b := g _ (packMem hl hr ht m) (R • (-x))
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_neg] at b
  rw [multEq h hl hr ψ p, transformScale _ hr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
  change _ ≤ C * (R^d/(total m L l R)^p/(max 1 (R*‖x‖))^n)
  exact le_of_eq (by ring)

lemma intMult (h : Symbol P Q m) (hc : Cut χ) (hl : l ≠ 0) (hr : 0 < R) (p : ℕ) :
    Integrable (mult P χ p l R) := by
  have co : Continuous P := by
    have e : P = fun y => Q (1,y) := by ext y; simp [h.hom 1 one_pos]
    rw [e]
    exact h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have ce : Continuous (mult P χ p l R) := by
    have c := hc.1.continuous
    unfold mult
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y
    apply pow_ne_zero
    intro e
    exact hl (by simpa using congrArg Complex.re e)
  apply ce.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V d) (2*R))
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! e
  have g : 2 ≤ ‖R⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, le_inv_mul_iff₀ hr]
    linarith
  exact hy (by simp [mult,hc.2.2 _ g])

lemma minusFourier {f g : V d → ℂ} (hf : Integrable f) (hg : Integrable g) (x : V d) :
    𝓕 f x - 𝓕 g x = 𝓕 (fun y => f y - g y) x := by
  simp only [Real.fourier_eq, smul_sub]
  exact (integral_sub ((Real.fourierIntegral_convergent_iff x).mpr hf)
    ((Real.fourierIntegral_convergent_iff x).mpr hg)).symm

def annulus (χ : V d → ℝ) (y : V d) := χ y - χ ((2:ℝ) • y)

lemma stepEq (h : Symbol P Q m) (hc : Cut χ) (hl : l ≠ 0) (p j : ℕ) (x : V d) :
    trunc P χ p l x (j+1) - trunc P χ p l x j =
      𝓕 (mult P (annulus χ) p l (2^(j+1))) (-x) := by
  change 𝓕 (mult P χ p l (2^(j+1))) (-x) - 𝓕 (mult P χ p l (2^j)) (-x) = _
  rw [minusFourier (intMult h hc hl (by positivity) p)
    (intMult h hc hl (by positivity) p)]
  have e (y : V d) : (2:ℝ) • (((2:ℝ)^(j+1))⁻¹ • y) = ((2:ℝ)^j)⁻¹ • y := by
    rw [smul_smul, show (2:ℝ)*((2:ℝ)^(j+1))⁻¹ = ((2:ℝ)^j)⁻¹ by rw [pow_succ]; field_simp]
  unfold mult
  simp only [annulus, e, Complex.ofReal_sub, sub_div]

lemma diffEq (h : Symbol P Q m) (hc : Cut χ) (hg : Cut ψ) (hl : l ≠ 0) (p j : ℕ) (x : V d) :
    trunc P χ p l x j - trunc P ψ p l x j =
      𝓕 (mult P (fun y => χ y - ψ y) p l (2^j)) (-x) := by
  change 𝓕 (mult P χ p l (2^j)) (-x) - 𝓕 (mult P ψ p l (2^j)) (-x) = _
  rw [minusFourier (intMult h hc hl (by positivity) p)
    (intMult h hg hl (by positivity) p)]
  unfold mult
  simp only [Complex.ofReal_sub, sub_div]

lemma innerWindow (hc : Cut χ) : Window {1} χ :=
  ⟨isCompact_singleton, by simp,hc.1,hc.2.2,by simp⟩

lemma annWindow (hc : Cut χ) : Window (Icc 0 1) (annulus χ) := by
  have c := hc.1
  refine ⟨isCompact_Icc,fun _ h => h.1, ?_, ?_, ?_⟩
  · unfold annulus; fun_prop
  · intro y hy
    have k : 2 ≤ ‖(2:ℝ) • y‖ := by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith
    rw [annulus,hc.2.2 _ hy,hc.2.2 _ k,sub_self]
  · intro _ y hy
    have k : ‖(2:ℝ) • y‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith
    rw [annulus,hc.2.1 y (by linarith),hc.2.1 _ k,sub_self]

lemma diffWindow (hc : Cut χ) (hg : Cut ψ) : Window (Icc 0 1) (fun y => χ y - ψ y) := by
  refine ⟨isCompact_Icc,fun _ h => h.1,hc.1.sub hg.1, ?_, ?_⟩
  · intro y hy
    rw [hc.2.2 _ hy,hg.2.2 _ hy,sub_self]
  · intro _ y hy
    rw [hc.2.1 y (by linarith),hg.2.1 y (by linarith),sub_self]

def block (P χ : V d → ℝ) (p : ℕ) (l : ℝ) (x : V d) : ℕ → ℂ
  | 0 => trunc P χ p l x 0
  | j+1 => trunc P χ p l x (j+1) - trunc P χ p l x j

lemma invScale (j : ℕ) : ((2:ℝ)^j)⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

lemma majorPos (hl : L ≤ |l|) (d m p n j : ℕ) (r : ℝ) :
    0 ≤ major d m p n L l r j := by
  have e := sub_nonneg.mpr hl
  unfold major
  positivity

lemma blockBound (h : Symbol P Q m) (hL : 0 < L) (hc : Cut χ) (p n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, L ≤ |l| → ∀ x j,
      ‖block P χ p l x j‖ ≤ C * major d m p n L l ‖x‖ j := by
  obtain ⟨A,ha,a⟩ := multBound h hL (innerWindow hc) p n
  obtain ⟨B,hb,b⟩ := multBound h hL (annWindow hc) p n
  refine ⟨A+B,by positivity,fun l hl x j => ?_⟩
  have pos := majorPos hl d m p n j ‖x‖
  cases j with
  | zero =>
    exact (a l hl 0 (by simp) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) pos)
  | succ j =>
    rw [block,stepEq h hc (abs_pos.mp (hL.trans_le hl))]
    exact (b l hl _ (invScale _) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) pos)

lemma diffBound (h : Symbol P Q m) (hL : 0 < L) (hc : Cut χ) (hg : Cut ψ) (p n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, L ≤ |l| → ∀ x j,
      ‖trunc P χ p l x j - trunc P ψ p l x j‖ ≤ C * major d m p n L l ‖x‖ j := by
  obtain ⟨B,hb,b⟩ := multBound h hL (diffWindow hc hg) p n
  refine ⟨B,hb,fun l hl x j => ?_⟩
  rw [diffEq h hc hg (abs_pos.mp (hL.trans_le hl))]
  exact b l hl j (invScale _) x

lemma cutExists (d : ℕ) : ∃ χ : V d → ℝ, Cut χ := by
  let c : ContDiffBump (0:V d) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨c,c.contDiff,fun y hy => c.one_of_mem_closedBall ?_,
    fun y hy => c.zero_of_le_dist ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact hy
  · rw [dist_zero_right]
    exact hy

lemma ratio (hn : d < n) (m p : ℕ) : 0 < rate d m p n ∧ rate d m p n < 1 := by
  unfold rate
  refine ⟨by positivity,?_⟩
  rw [div_lt_one (by positivity)]
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hn).trans_le
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

variable {r : ℝ}

lemma majorBound (hl : L ≤ |l|) (hx : 0 < r) (d m p n j : ℕ) :
    major d m p n L l r j ≤ (rate d m p n)^j / r^n := by
  let R := (2:ℝ)^j
  have hR : 0 < R := by unfold R; positivity
  calc
    _ ≤ R^d / (R^m)^p / (R*r)^n := by
      change R^d / (R^m + (|l| - L))^p / (max 1 (R*r))^n ≤ _
      have q : 0 ≤ |l| - L := sub_nonneg.mpr hl
      gcongr
      · exact le_add_of_nonneg_right q
      · exact le_max_right _ _
    _ = _ := by
      have e (i : ℕ) : R^i = ((2:ℝ)^i)^j := by
        unfold R
        rw [← pow_mul,← pow_mul,Nat.mul_comm]
      unfold rate
      rw [← pow_mul R m p,mul_pow,e d,e (m*p),e n,div_pow,mul_pow]
      ring

lemma summableMajor (hl : L ≤ |l|) (hx : 0 < r) (hn : d < n) (m p : ℕ) :
    Summable (major d m p n L l r) := by
  obtain ⟨a,b⟩ := ratio hn m p
  exact Summable.of_nonneg_of_le (fun j => majorPos hl d m p n j r)
    (majorBound hl hx d m p n) ((summable_geometric_of_lt_one a.le b).div_const _)

lemma tailBound {C : ℝ} (hc : 0 < C) (hl : L ≤ |l|) (hx : 0 < r) (hn : d < n)
    {f : ℕ → ℂ} (hs : Summable f) (hf : ∀ i, ‖f i‖ ≤ C * major d m p n L l r i)
    (j : ℕ) :
    ‖(∑' i, f i) - ∑ i ∈ Finset.range (j+1), f i‖ ≤
      C * (rate d m p n)^(j+1) / ((1 - rate d m p n) * r^n) := by
  rw [← hs.sum_add_tsum_nat_add (j+1),add_sub_cancel_left]
  obtain ⟨a,b⟩ := ratio hn m p
  let t := rate d m p n
  have v := ((summable_nat_add_iff (j+1)).mpr hs).norm
  have g := (hasSum_geometric_of_lt_one a.le b).mul_left (C*t^(j+1)/r^n)
  calc
    _ ≤ ∑' i, ‖f (i + (j+1))‖ := norm_tsum_le_tsum_norm v
    _ ≤ ∑' i : ℕ, C*t^(j+1)/r^n * t^i := by
      apply v.tsum_le_tsum _ g.summable
      intro i
      apply (hf _).trans
      apply (mul_le_mul_of_nonneg_left (majorBound hl hx d m p n _) hc.le).trans
      unfold t
      rw [pow_add _ i]
      exact le_of_eq (by ring)
    _ = _ := by rw [g.tsum_eq,← div_eq_mul_inv,div_div, mul_comm (1 - rate d m p n)]

lemma blockSum (P χ : V d → ℝ) (p : ℕ) (l : ℝ) (x : V d) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), block P χ p l x i) = trunc P χ p l x j := by
  induction j with
  | zero => simp [block]
  | succ j ih => rw [Finset.sum_range_succ,ih,block]; ring

lemma blockLimit (hs : Summable (block P χ p l x)) :
    Tendsto (trunc P χ p l x) atTop (𝓝 (∑' i, block P χ p l x i)) :=
  (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr (blockSum P χ p l x)

lemma independent (h : Symbol P Q m) (hL : 0 < L) (hc : Cut χ) (hg : Cut ψ)
    (hl : L ≤ |l|) (hs : Summable (major d m p n L l ‖x‖))
    (hf : Summable (block P χ p l x)) :
    (∑' i, block P χ p l x i) = ∑' i, block P ψ p l x i := by
  obtain ⟨B,_,b⟩ := blockBound h hL hg p n
  obtain ⟨D,_,e⟩ := diffBound h hL hc hg p n
  have ht : Summable (block P ψ p l x) := Summable.of_norm_bounded (hs.mul_left B) (b l hl x)
  have hd : Summable (fun i => trunc P χ p l x i - trunc P ψ p l x i) :=
    Summable.of_norm_bounded (hs.mul_left D) (e l hl x)
  exact sub_eq_zero.mp
    (tendsto_nhds_unique ((blockLimit hf).sub (blockLimit ht)) hd.tendsto_atTop_zero)

lemma sumBound {C : ℝ} (hs : Summable (major d m p n L l ‖x‖))
    (hf : Summable (block P χ p l x))
    (hb : ∀ j, ‖block P χ p l x j‖ ≤ C * major d m p n L l ‖x‖ j) :
    ‖∑' i, block P χ p l x i‖ ≤ C * ∑' i, major d m p n L l ‖x‖ i := by
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hb (hs.mul_left C))


end EllipticKernel
end

open EllipticKernel OMA.S_mo_120278

theorem OMA.solution : type_of% @OMA.S_mo_120278.main := by
  rintro d m p n _ _ hn P ⟨Q,a,b,c⟩ L hL
  have h : Symbol P Q m := ⟨a,b,c⟩
  obtain ⟨ψ,hg⟩ := cutExists d
  refine ⟨fun l x => ∑' i, block P ψ p l x i,fun χ hc => ?_⟩
  obtain ⟨C,hC,hb⟩ := blockBound h hL hc p n
  refine ⟨C,hC,fun l hl x hx => ?_⟩
  have hs := summableMajor hl (norm_pos_iff.mpr hx) hn m p
  have hf : Summable (block P χ p l x) := Summable.of_norm_bounded (hs.mul_left C) (hb l hl x)
  dsimp only
  rw [← independent h hL hc hg hl hs hf]
  refine ⟨blockLimit hf,hs,sumBound hs hf (hb l hl x),fun j => ?_⟩
  rw [← blockSum P χ p l x j]
  exact tailBound hC hl (norm_pos_iff.mpr hx) hn hf (hb l hl x) j

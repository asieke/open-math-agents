import OMAStatements.S_mo_71455

open Complex MeasureTheory Metric Real Set Filter
open scoped ComplexConjugate Topology ENNReal
open OMA.S_mo_71455

noncomputable section

namespace Bidisk71455

/-! The Poisson formula and elementary disk estimates. -/

lemma inDisk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk, mem_ball]

lemma disk_open : IsOpen disk := isOpen_ball

lemma one_sub_ne {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hu
  exact lt_irrefl _ hu

lemma denom {z w : ℂ} (hw : w ∈ disk) (hz : ‖z‖ ≤ 1) : 1 - conj w * z ≠ 0 := by
  apply one_sub_ne
  rw [norm_mul, Complex.norm_conj]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) (inDisk.mp hw)

def T (w z : ℂ) : ℂ := (z - w) / (1 - conj w * z)

lemma T_smooth {w : ℂ} (hw : w ∈ disk) : DiffContOnCl ℂ (T w) (ball 0 1) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have h : ‖z‖ ≤ 1 := by
    simpa [mem_closedBall] using closure_ball_subset_closedBall hz
  exact (((differentiableAt_id.sub_const w).div
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul (conj w)))
    (denom hw h))).differentiableWithinAt

def weight (z : ℂ) (t : ℝ) : ℝ := poissonKernel 0 z (circleMap 0 1 t)

lemma poisson {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    (2 * π)⁻¹ • (∫ t in 0..2 * π, weight z t • T w (circleMap 0 1 t)) = T w z :=
  (T_smooth hw).circleAverage_poissonKernel_smul hz

lemma G_id {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    G id z w = T w z := poisson hz hw

lemma unit_circle (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by simp [norm_circleMap_zero]

lemma circle_ne (t : ℝ) : circleMap 0 1 t ≠ 0 :=
  norm_pos_iff.mp (by rw [unit_circle]; norm_num)

lemma circle_sub_ne {z : ℂ} (hz : z ∈ disk) (t : ℝ) : circleMap 0 1 t - z ≠ 0 := by
  intro he
  have := inDisk.mp hz
  rw [← sub_eq_zero.mp he, unit_circle] at this
  exact lt_irrefl _ this

lemma weight_pos {z : ℂ} (hz : z ∈ disk) (t : ℝ) : 0 < weight z t := by
  simp only [weight, poissonKernel, sub_zero, unit_circle, one_pow]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (inDisk.mp hz) (by norm_num)))
    (pow_pos (norm_pos_iff.mpr (circle_sub_ne hz t)) 2)

lemma gap (z w : ℂ) :
    ‖1 - conj w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma defect {z : ℂ} (hz : z ∈ disk) : 0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (inDisk.mp hz) (by norm_num))

lemma T_mem {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) : T w z ∈ disk := by
  rw [inDisk, T, norm_div, div_lt_one (norm_pos_iff.mpr (denom hw (inDisk.mp hz).le))]
  have h := mul_pos (defect hz) (defect hw)
  rw [← gap] at h
  nlinarith [norm_nonneg (1 - conj w * z)]

/-! An elementary primitive of the angular Poisson kernel. -/

def ph (z : ℂ) (t : ℝ) : ℝ := (Complex.log (1 - z / circleMap 0 1 t)).im

lemma ph_slit {z : ℂ} (hz : z ∈ disk) (t : ℝ) :
    1 - z / circleMap 0 1 t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re]
  apply sub_pos.mpr
  refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
  rwa [norm_div, unit_circle, div_one, ← inDisk]

lemma ph_analytic {z : ℂ} (hz : z ∈ disk) (t : ℝ) : AnalyticAt ℝ (ph z) t := by
  have hc : AnalyticAt ℝ (circleMap 0 1) t := by
    change AnalyticAt ℝ (fun x => circleMap 0 1 x) t
    simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]
    have ha : AnalyticAt ℝ (fun x : ℝ => (x : ℂ) * I) t :=
      (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
    exact ((analyticAt_cexp (z := t * I)).restrictScalars (𝕜 := ℝ)).comp
      (f := fun x : ℝ => (x : ℂ) * I) ha
  have hu : AnalyticAt ℝ (fun s => 1 - z / circleMap 0 1 s) t :=
    analyticAt_const.sub (analyticAt_const.div hc (circle_ne t))
  exact (Complex.imCLM.analyticAt _).comp
    (((analyticAt_clog (ph_slit hz t)).restrictScalars (𝕜 := ℝ)).comp
      (f := fun s => 1 - z / circleMap 0 1 s) hu)

lemma ph_deriv {z : ℂ} (hz : z ∈ disk) (t : ℝ) :
    HasDerivAt (ph z) (z / (circleMap 0 1 t - z)).re t := by
  have h := (((hasDerivAt_const t z).fun_div (hasDerivAt_circleMap 0 1 t)
    (circle_ne t)).const_sub 1).clog_real (ph_slit hz t)
  have e : -(0 * circleMap 0 1 t - z * (circleMap 0 1 t * I)) /
      circleMap 0 1 t ^ 2 / (1 - z / circleMap 0 1 t) =
      z / (circleMap 0 1 t - z) * I := by
    have h₁ := circle_ne t
    have h₂ := circle_sub_ne hz t
    have h₃ : 1 - z / circleMap 0 1 t ≠ 0 := slitPlane_ne_zero (ph_slit hz t)
    field_simp
    ring
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  simp only [Complex.imCLM_apply, neg_div] at e ⊢
  rw [e, Complex.mul_I_im]

def prim (z : ℂ) (t : ℝ) : ℝ := t + 2 * ph z t - 2 * ph z 0

lemma prim_analytic {z : ℂ} (hz : z ∈ disk) (t : ℝ) : AnalyticAt ℝ (prim z) t :=
  (analyticAt_id.add (analyticAt_const.mul (ph_analytic hz t))).sub analyticAt_const

lemma prim_deriv {z : ℂ} (hz : z ∈ disk) (t : ℝ) :
    HasDerivAt (prim z) (weight z t) t := by
  refine (((hasDerivAt_id t).add ((ph_deriv hz t).const_mul 2)).sub_const
    (2 * ph z 0)).congr_deriv ?_
  have e : (circleMap 0 1 t + z) / (circleMap 0 1 t - z) =
      1 + 2 * (z / (circleMap 0 1 t - z)) := by
    have h := circle_sub_ne hz t
    field_simp
    ring
  simp only [weight, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel, sub_zero, e, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

lemma prim_zero (z : ℂ) : prim z 0 = 0 := by simp [prim]

lemma prim_period (z : ℂ) (t : ℝ) : prim z (t + 2 * π) = prim z t + 2 * π := by
  simp only [prim, ph, periodic_circleMap 0 1 t]
  ring

lemma ph_bound (z : ℂ) (t : ℝ) : |ph z t| ≤ π := by
  rw [ph, Complex.log_im]
  exact Complex.abs_arg_le_pi _

lemma prim_bound (z : ℂ) (t : ℝ) :
    t - 4 * π ≤ prim z t ∧ prim z t ≤ t + 4 * π := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (ph_bound z t)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (ph_bound z 0)
  unfold prim
  constructor <;> linarith

/-! Transport by matching cumulative masses. -/

def middle (a b : ℂ) (t : ℝ) : ℝ := (prim a t + prim b t) / 2

def density (a b : ℂ) (t : ℝ) : ℝ := (weight a t + weight b t) / 2

lemma mid_analytic {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (t : ℝ) :
    AnalyticAt ℝ (middle a b) t :=
  ((prim_analytic ha t).add (prim_analytic hb t)).div analyticAt_const (by norm_num)

lemma mid_deriv {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (t : ℝ) :
    HasDerivAt (middle a b) (density a b t) t :=
  ((prim_deriv ha t).add (prim_deriv hb t)).div_const 2

lemma mid_pos {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (t : ℝ) :
    0 < density a b t := half_pos (add_pos (weight_pos ha t) (weight_pos hb t))

lemma mid_mono {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) :
    StrictMono (middle a b) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(mid_deriv ha hb t).deriv]
  exact mid_pos ha hb t

lemma mid_surj {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) :
    Function.Surjective (middle a b) := by
  intro y
  have hc : Continuous (middle a b) :=
    continuous_iff_continuousAt.mpr fun t => (mid_analytic ha hb t).continuousAt
  apply intermediate_value_univ (y - 4 * π) (y + 4 * π) hc
  unfold middle
  constructor
  · linarith [(prim_bound a (y - 4 * π)).2, (prim_bound b (y - 4 * π)).2]
  · linarith [(prim_bound a (y + 4 * π)).1, (prim_bound b (y + 4 * π)).1]

def liftMap (z a b : ℂ) (t : ℝ) : ℝ := Function.invFun (middle a b) (prim z t)

lemma matched {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (z : ℂ) (t : ℝ) :
    middle a b (liftMap z a b t) = prim z t :=
  Function.rightInverse_invFun (mid_surj ha hb) _

lemma lift_zero {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (z : ℂ) :
    liftMap z a b 0 = 0 := by
  apply (mid_mono ha hb).injective
  rw [matched ha hb]
  simp [prim_zero, middle]

lemma lift_period {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk) (z : ℂ) (t : ℝ) :
    liftMap z a b (t + 2 * π) = liftMap z a b t + 2 * π := by
  apply (mid_mono ha hb).injective
  rw [matched ha hb, prim_period, ← matched ha hb z t]
  unfold middle
  rw [prim_period, prim_period]
  ring

lemma lift_analytic {z a b : ℂ} (hz : z ∈ disk) (ha : a ∈ disk) (hb : b ∈ disk) (t : ℝ) :
    AnalyticAt ℝ (liftMap z a b) t := by
  have hinv : AnalyticAt ℝ (Function.invFun (middle a b)) (prim z t) := by
    rw [← matched ha hb z t]
    apply (analyticAt_comp_iff_of_deriv_ne_zero (mid_analytic ha hb _) _).mp
    · have e : Function.invFun (middle a b) ∘ middle a b = id :=
        funext (Function.leftInverse_invFun (mid_mono ha hb).injective)
      rw [e]
      exact analyticAt_id
    · rw [(mid_deriv ha hb _).deriv]
      exact (mid_pos ha hb _).ne'
  exact hinv.comp (prim_analytic hz t)

lemma lift_balance {z a b : ℂ} (hz : z ∈ disk) (ha : a ∈ disk) (hb : b ∈ disk) (t : ℝ) :
    density a b (liftMap z a b t) * deriv (liftMap z a b) t = weight z t := by
  have d := (mid_deriv ha hb (liftMap z a b t)).comp t
    (lift_analytic hz ha hb t).differentiableAt.hasDerivAt
  have e : middle a b ∘ liftMap z a b = prim z := funext (matched ha hb z)
  rw [e] at d
  exact d.unique (prim_deriv hz t)

lemma lift_regular {z a b : ℂ} (hz : z ∈ disk) (ha : a ∈ disk) (hb : b ∈ disk) :
    RegularLift (liftMap z a b) := by
  have pos : ∀ t, 0 < deriv (liftMap z a b) t := by
    intro t
    exact pos_of_mul_pos_right ((lift_balance hz ha hb t).symm ▸ weight_pos hz t)
      (mid_pos ha hb _).le
  exact ⟨strictMono_of_deriv_pos pos, lift_period ha hb z, lift_analytic hz ha hb, pos⟩

lemma weight_cont {a : ℂ} (ha : a ∈ disk) : Continuous (weight a) := by
  have h : weight a = deriv (prim a) := funext fun t => (prim_deriv ha t).deriv.symm
  rw [h]
  exact continuous_iff_continuousAt.mpr fun t => (prim_analytic ha t).deriv.continuousAt

lemma circ_cont {w : ℂ} (hw : w ∈ disk) : Continuous (fun t => T w (circleMap 0 1 t)) := by
  unfold T
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => denom hw (unit_circle t).le

lemma transported {z a b w : ℂ} (hz : z ∈ disk) (ha : a ∈ disk) (hb : b ∈ disk)
    (hw : w ∈ disk) :
    G (liftMap z a b) z w = (1 / 2 : ℝ) • (T w a + T w b) := by
  let h := liftMap z a b
  let f := fun t => T w (circleMap 0 1 t)
  let g := fun t => density a b t • f t
  have cf : Continuous f := circ_cont hw
  have cg : Continuous g := (((weight_cont ha).add (weight_cont hb)).div_const 2).smul cf
  have cy : Continuous (deriv h) := continuous_iff_continuousAt.mpr fun t =>
    (lift_analytic hz ha hb t).deriv.continuousAt
  have e₀ : h 0 = 0 := lift_zero ha hb z
  have e₁ : h (2 * π) = 2 * π := by
    simpa only [zero_add, lift_zero ha hb] using lift_period ha hb z 0
  have changeVar := intervalIntegral.integral_deriv_smul_comp
    (a := 0) (b := 2 * π) (f := h) (f' := deriv h)
    (fun t _ => (lift_analytic hz ha hb t).differentiableAt.hasDerivAt) cy.continuousOn cg
  rw [e₀, e₁] at changeVar
  have splitting : g = fun t => (1 / 2 : ℝ) • (weight a t • f t + weight b t • f t) := by
    funext t
    change ((weight a t + weight b t) / 2) • f t = _
    rw [← add_smul, smul_smul]
    congr 1
    ring
  calc
    G h z w = (2 * π)⁻¹ • (∫ t in 0..2 * π, deriv h t • (g ∘ h) t) := by
      apply congrArg ((2 * π)⁻¹ • ·)
      apply intervalIntegral.integral_congr
      intro t _
      change weight z t • f (h t) = deriv h t • density a b (h t) • f (h t)
      rw [smul_smul, mul_comm, lift_balance hz ha hb]
    _ = (2 * π)⁻¹ • (∫ t in 0..2 * π, g t) := by rw [changeVar]
    _ = _ := by
      rw [splitting, intervalIntegral.integral_smul, intervalIntegral.integral_add
        (f := fun t => weight a t • f t) (g := fun t => weight b t • f t)
        (((weight_cont ha).smul cf).intervalIntegrable _ _)
        (((weight_cont hb).smul cf).intervalIntegrable _ _), smul_comm, smul_add]
      rw [← poisson ha hw, ← poisson hb hw]

/-- The two centers 1/2 ± 5i/6 yield the same mean at 4/9 ± 2i/9. -/
lemma collision (z : ℂ) (hz : z ∈ disk) :
    ∃ h : ℝ → ℝ, RegularLift h ∧ ¬ InjOn (G h z) disk := by
  let a : ℂ := 1 / 2 + 5 / 6 * I
  let u : ℂ := 4 / 9 + 2 / 9 * I
  have ha : a ∈ disk := by
    rw [inDisk, Complex.norm_def, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num [a, Complex.normSq_apply]
  have hu : u ∈ disk := by
    rw [inDisk, Complex.norm_def, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num [u, Complex.normSq_apply]
  have hb : conj a ∈ disk := by simpa only [inDisk, Complex.norm_conj] using ha
  have hv : conj u ∈ disk := by simpa only [inDisk, Complex.norm_conj] using hu
  have hne : u ≠ conj u := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    norm_num [u] at this
  refine ⟨liftMap z a (conj a), lift_regular hz ha hb, fun hinj => hne (hinj hu hv ?_)⟩
  rw [transported hz ha hb hu, transported hz ha hb hv]
  apply congrArg ((1 / 2 : ℝ) • ·)
  apply Complex.ext <;> norm_num [T, u, a, map_ofNat, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

/-! The identity boundary map gives a bi-Lipschitz map in the second variable. -/

lemma clear_T {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    (1 - conj w * z) * T w z = z - w :=
  mul_div_cancel₀ _ (denom hw (inDisk.mp hz).le)

lemma T_onto {z y : ℂ} (hz : z ∈ disk) (hy : y ∈ disk) :
    ∃ w ∈ disk, T w z = y := by
  let c := z * y
  let p := z - y
  let w := (p + c * conj p) / (1 - c * conj c)
  have hc : ‖c‖ < 1 := by
    rw [show c = z * y from rfl, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (inDisk.mp hy).le) (inDisk.mp hz)
  have h₀ : 1 - c * conj c ≠ 0 := by
    apply one_sub_ne
    rw [norm_mul, Complex.norm_conj, ← sq]
    exact pow_lt_one₀ (norm_nonneg _) hc (by norm_num)
  have e : w - c * conj w = p := by
    unfold w
    have den : conj (1 - c * conj c) = 1 - c * conj c := by
      rw [map_sub, map_one, map_mul, starRingEnd_self_apply, mul_comm (conj c) c]
    have num : conj (p + c * conj p) = conj p + conj c * p := by
      rw [map_add, map_mul, starRingEnd_self_apply]
    rw [map_div₀, den, num]
    field_simp
    ring
  have he : z - w = (1 - conj w * z) * y := by
    unfold p c at e
    linear_combination -e
  have hd : 1 - conj w * z ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    have h' := sub_eq_zero.mp he
    exact denom (h' ▸ hz) (inDisk.mp hz).le h
  have hw : w ∈ disk := by
    have hp := mul_pos (pow_pos (norm_pos_iff.mpr hd) 2) (defect hy)
    have ht := gap z w
    rw [he, norm_mul, mul_pow] at ht
    have h : 0 < 1 - ‖w‖ ^ 2 := pos_of_mul_pos_right (by linarith :
      0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) (defect hz).le
    rw [inDisk]
    nlinarith
  exact ⟨w, hw, (div_eq_iff hd).mpr (he.trans (mul_comm _ _))⟩

lemma T_bound {z u v : ℂ} (hz : z ∈ disk) (hu : u ∈ disk) (hv : v ∈ disk) :
    dist (T u z) (T v z) ≤ (1 + ‖z‖) / (1 - ‖z‖) * dist u v ∧
    dist u v ≤ (1 + ‖z‖) / (1 - ‖z‖) * dist (T u z) (T v z) := by
  have e : (1 - conj u * z) * (T u z - T v z) =
      (v - u) + conj (u - v) * z * T v z := by
    rw [map_sub]
    linear_combination clear_T hz hu - clear_T hz hv
  have a : ‖conj u * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (inDisk.mp hu).le
  have b : ‖conj (u - v) * z * T v z‖ ≤ ‖u - v‖ * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (by positivity) (inDisk.mp (T_mem hz hv)).le
  have low : 1 - ‖z‖ ≤ ‖1 - conj u * z‖ := by
    have l := norm_sub_norm_le (1 : ℂ) (conj u * z)
    rw [norm_one] at l
    linarith
  have high : ‖1 - conj u * z‖ ≤ 1 + ‖z‖ := by
    have l := norm_sub_le (1 : ℂ) (conj u * z)
    rw [norm_one] at l
    linarith
  have t := norm_add_le (v - u) (conj (u - v) * z * T v z)
  have s := norm_sub_le ((1 - conj u * z) * (T u z - T v z)) (conj (u - v) * z * T v z)
  rw [← e, norm_mul, norm_sub_rev v u] at t
  rw [e, add_sub_cancel_right, ← e, norm_mul, norm_sub_rev v u] at s
  have hz' := sub_pos.mpr (inDisk.mp hz)
  simp only [dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ hz']
  constructor
  · linarith [mul_le_mul_of_nonneg_right low (norm_nonneg (T u z - T v z))]
  · linarith [mul_le_mul_of_nonneg_right high (norm_nonneg (T u z - T v z))]

lemma id_biLip (z : ℂ) (hz : z ∈ disk) : BiLipDisk (G id z) := by
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [G_id hz hw]
      exact T_mem hz hw
    · intro y hy
      obtain ⟨w, hw, e⟩ := T_onto hz hy
      exact ⟨w, hw, (G_id hz hw).trans e⟩
  · refine ⟨(1 + ‖z‖) / (1 - ‖z‖), div_pos (by positivity)
      (sub_pos.mpr (inDisk.mp hz)), ?_⟩
    intro u hu v hv
    rw [G_id hz hu, G_id hz hv]
    exact T_bound hz hu hv

lemma id_regular : RegularLift id :=
  ⟨strictMono_id, fun _ => rfl, fun _ => analyticAt_id, fun t => by simp⟩

lemma id_holomorphic (w : ℂ) (hw : w ∈ disk) :
    DifferentiableOn ℂ (fun z => G id z w) disk :=
  (T_smooth hw).differentiableOn.congr fun _ hz => G_id hz hw

/-! Pure derivatives in either variable for the identity boundary map. -/

lemma dbar_analytic {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℝ f w) :
    AnalyticAt ℝ (dbar f) w := by
  have ev (v : ℂ) : AnalyticAt ℝ (fun w => fderiv ℝ f w v) w :=
    ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp hf.fderiv
  exact ((ev 1).add (analyticAt_const.mul (ev I))).div analyticAt_const (by norm_num)

lemma dbar_mul {f : ℂ → ℂ} {z w : ℂ} (hf : AnalyticAt ℝ f w) :
    dbar (fun y => (z - y) * f y) w = (z - w) * dbar f w := by
  have ha : DifferentiableAt ℝ (fun y : ℂ => z - y) w := by fun_prop
  unfold dbar
  rw [fderiv_fun_mul ha hf.differentiableAt, fderiv_const_sub, fderiv_fun_id]
  simp only [add_apply, smul_apply,
    neg_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  linear_combination -(f w / 2) * Complex.I_sq

lemma dbar_factor {z : ℂ} (hz : z ∈ disk) (k : ℕ) :
    ∃ f : ℂ → ℂ, (∀ w ∈ disk, AnalyticAt ℝ f w) ∧
      ∀ w ∈ disk, (dbar^[k] (G id z)) w = (z - w) * f w := by
  induction k with
  | zero =>
    refine ⟨fun w => (1 - conj w * z)⁻¹, ?_, ?_⟩
    · intro w hw
      have h : AnalyticAt ℝ (fun v : ℂ => conj v) w :=
        Complex.conjCLE.toContinuousLinearMap.analyticAt w
      exact (analyticAt_const.sub (h.mul analyticAt_const)).inv (denom hw (inDisk.mp hz).le)
    · intro w hw
      simp only [Function.iterate_zero_apply, G_id hz hw, T, div_eq_mul_inv]
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨dbar f, fun w hw => dbar_analytic (hf w hw), ?_⟩
    intro w hw
    have h : (dbar^[k] (G id z)) =ᶠ[𝓝 w] fun y => (z - y) * f y :=
      eventuallyEq_of_mem (disk_open.mem_nhds hw) he
    rw [Function.iterate_succ_apply', ← dbar_mul (hf w hw) (z := z)]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) h.fderiv_eq

lemma dbar_zero (k : ℕ) (z : ℂ) (hz : z ∈ disk) :
    (dbar^[k] (G id z)) z = 0 := by
  obtain ⟨_, _, e⟩ := dbar_factor hz k
  rw [e z hz, sub_self, zero_mul]

def zFormula (n : ℕ) (w z : ℂ) : ℂ :=
  ((n + 1).factorial : ℂ) * conj w ^ n * (1 - w * conj w) / (1 - conj w * z) ^ (n + 2)

lemma T_deriv {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    HasDerivAt (T w) (zFormula 0 w z) z := by
  refine (((hasDerivAt_id' z).sub_const w).fun_div
    (((hasDerivAt_id' z).const_mul (conj w)).const_sub 1)
    (denom hw (inDisk.mp hz).le)).congr_deriv ?_
  norm_num [zFormula]
  ring

lemma zFormula_deriv (n : ℕ) {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    HasDerivAt (zFormula n w) (zFormula (n + 1) w z) z := by
  have hd := denom hw (inDisk.mp hz).le
  have hb := (((hasDerivAt_id' z).const_mul (conj w)).const_sub 1).pow (n + 2)
  refine ((hasDerivAt_const z (((n + 1).factorial : ℂ) * conj w ^ n * (1 - w * conj w))).fun_div
    hb (pow_ne_zero _ hd)).congr_deriv ?_
  simp only [Pi.pow_apply, zFormula, Nat.factorial_succ (n + 1), Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, show n + 2 - 1 = n + 1 by omega]
  field_simp
  ring

lemma dz_formula (n : ℕ) {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    dz (n + 1) id (z, w) = zFormula n w z := by
  induction n generalizing z with
  | zero =>
    have he : (fun z => G id z w) =ᶠ[𝓝 z] T w :=
      eventuallyEq_of_mem (disk_open.mem_nhds hz) fun _ h => G_id h hw
    simp only [dz, zero_add, iteratedDeriv_one]
    exact he.deriv_eq.trans (T_deriv hz hw).deriv
  | succ n ih =>
    have he : iteratedDeriv (n + 1) (fun z => G id z w) =ᶠ[𝓝 z] zFormula n w :=
      eventuallyEq_of_mem (disk_open.mem_nhds hz) fun _ h => ih h
    rw [dz, iteratedDeriv_succ]
    exact he.deriv_eq.trans (zFormula_deriv n hz hw).deriv

/-! Three small directions at a singular boundary point.
An annulus of thickness r in w and a disk of radius r in z have product volume
comparable to r cubed, even when the disk is centered at the varying point w. -/

def bidisk : Set (ℂ × ℂ) := disk ×ˢ disk

lemma bidisk_meas : MeasurableSet bidisk := (disk_open.prod disk_open).measurableSet

lemma bidisk_compact : IsCompact (closure bidisk) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).closure_of_subset
    (prod_mono ball_subset_closedBall ball_subset_closedBall)

lemma bidisk_finite : (volume : Measure (ℂ × ℂ)) bidisk < ∞ :=
  lt_of_le_of_lt (measure_mono subset_closure) bidisk_compact.measure_lt_top

def tube (A : Set ℂ) (r : ℝ) : Set (ℂ × ℂ) :=
  {x | x.2 ∈ A ∧ dist x.1 x.2 < r}

lemma tube_meas {A : Set ℂ} (hA : MeasurableSet A) (r : ℝ) : MeasurableSet (tube A r) :=
  (hA.preimage measurable_snd).inter
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet

lemma tube_volume {A : Set ℂ} (hA : MeasurableSet A) (r : ℝ) :
    volume (tube A r) = volume (ball (0 : ℂ) r) * volume A := by
  classical
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (tube_meas hA r)]
  have e : (fun w : ℂ => volume ((fun z : ℂ => (z, w)) ⁻¹' tube A r)) =
      A.indicator (fun _ => volume (ball (0 : ℂ) r)) := by
    funext w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have he : (fun z : ℂ => (z, w)) ⁻¹' tube A r = ball w r := by
        ext z
        simp [tube, hw, mem_ball]
      rw [he, Complex.volume_ball, Complex.volume_ball]
    · rw [indicator_of_notMem hw]
      simp [tube, hw]
  rw [e, lintegral_indicator hA, setLIntegral_const]

lemma area {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : ℂ) r) = r ^ 2 * π := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  rfl

lemma tube_real {A : Set ℂ} (hA : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (tube A r) = (r ^ 2 * π) * volume.real A := by
  rw [← area hr, measureReal_def, tube_volume hA, ENNReal.toReal_mul]
  rfl

def belt (r : ℝ) : Set ℂ := ball 0 (1 - r) \ ball 0 (1 - 2 * r)

lemma belt_meas (r : ℝ) : MeasurableSet (belt r) :=
  measurableSet_ball.diff measurableSet_ball

lemma belt_area {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    volume.real (tube (belt r) r) = π ^ 2 * r ^ 3 * (2 - 3 * r) := by
  rw [tube_real (belt_meas r) hr.le, belt, measureReal_sdiff
    (ball_subset_ball (by linarith : 1 - 2 * r ≤ 1 - r)) measurableSet_ball
      measure_ball_lt_top.ne, area (by linarith), area (by linarith)]
  ring

lemma tube_sub {r : ℝ} (hr : 0 < r) : tube (belt r) r ⊆ bidisk := by
  rintro ⟨z,w⟩ ⟨⟨h₁, _⟩, h₂⟩
  change w ∈ ball (0 : ℂ) (1 - r) at h₁
  change dist z w < r at h₂
  rw [mem_ball, dist_zero_right] at h₁
  rw [dist_eq_norm] at h₂
  exact ⟨inDisk.mpr (by linarith [norm_sub_norm_le z w]), inDisk.mpr (by linarith)⟩

lemma small_volume : Tendsto ((volume.restrict bidisk) ∘ fun r => tube (belt r) r)
    (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => π ^ 2 * r ^ 3 * (2 - 3 * r)) (𝓝[>] 0) (𝓝 0) :=
    by
      have hc : Continuous (fun r : ℝ => π ^ 2 * r ^ 3 * (2 - 3 * r)) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have h := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with r hr hr'
  have hp : 0 < r := hr
  have hq : r < 1 / 4 := hr'
  rw [Function.comp_apply, Measure.restrict_apply (tube_meas (belt_meas _) _),
    inter_eq_left.mpr (tube_sub hp), ← belt_area hp hq.le, measureReal_def,
    ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono (tube_sub hp)) bidisk_finite).ne]

def size (x : ℂ × ℂ) : ℝ := ‖1 - conj x.2 * x.1‖

lemma formula_norm (n : ℕ) {x : ℂ × ℂ} (hx : x ∈ bidisk) :
    ‖dz (n + 1) id x‖ =
      (n + 1).factorial * ‖x.2‖ ^ n * (1 - ‖x.2‖ ^ 2) / size x ^ (n + 2) := by
  rcases x with ⟨z,w⟩
  have h : ‖1 - w * conj w‖ = 1 - ‖w‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (defect hx.2)]
  rw [dz_formula n hx.1 hx.2, zFormula, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_conj, Complex.norm_natCast, h]
  rfl

lemma size_pos {x : ℂ × ℂ} (hx : x ∈ bidisk) : 0 < size x :=
  norm_pos_iff.mpr (denom hx.2 (inDisk.mp hx.1).le)

lemma size_bounds {x : ℂ × ℂ} (hx : x ∈ bidisk) :
    1 - ‖x.2‖ ≤ size x ∧ dist x.1 x.2 ≤ size x ∧ size x ≤ 2 := by
  have h : ‖conj x.2 * x.1‖ ≤ ‖x.2‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (inDisk.mp hx.1).le
  have he := gap x.1 x.2
  have l := norm_sub_norm_le (1 : ℂ) (conj x.2 * x.1)
  have u := norm_sub_le (1 : ℂ) (conj x.2 * x.1)
  rw [norm_one] at l u
  rw [size, dist_eq_norm]
  refine ⟨by linarith, ?_, by linarith [inDisk.mp hx.2]⟩
  nlinarith [mul_pos (defect hx.1) (defect hx.2), norm_nonneg (1 - conj x.2 * x.1)]

def lowerC (n : ℕ) : ℝ := ((n + 1).factorial : ℝ) * (1 / 2) ^ n / 5 ^ (n + 2)

lemma lowerC_pos (n : ℕ) : 0 < lowerC n := by
  unfold lowerC
  positivity

lemma large_on_tube (n : ℕ) {x : ℂ × ℂ} {r : ℝ} (hr : 0 < r) (hq : r ≤ 1 / 4)
    (hx : x ∈ tube (belt r) r) :
    lowerC n / r ^ (n + 1) ≤ ‖dz (n + 1) id x‖ := by
  have h := tube_sub hr hx
  have hw := inDisk.mp h.2
  have a : ‖x.2‖ < 1 - r := by simpa [mem_ball] using hx.1.1
  have b : 1 - 2 * r ≤ ‖x.2‖ := by simpa [mem_ball] using hx.1.2
  have d : ‖x.1 - x.2‖ < r := by simpa [dist_eq_norm] using hx.2
  have hs : size x ≤ 5 * r := by
    have e : 1 - conj x.2 * x.1 =
        (1 - x.2 * conj x.2) - conj x.2 * (x.1 - x.2) := by ring
    unfold size
    rw [e]
    apply le_trans (norm_sub_le _ _)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (defect h.2), norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (1 - ‖x.2‖), mul_le_of_le_one_left (norm_nonneg (x.1 - x.2)) hw.le]
  have he : 1 / 2 ≤ ‖x.2‖ := by linarith
  have hf : r ≤ 1 - ‖x.2‖ ^ 2 := by nlinarith
  rw [formula_norm n h]
  calc
    lowerC n / r ^ (n + 1) =
        ((n + 1).factorial : ℝ) * (1 / 2) ^ n * r / (5 * r) ^ (n + 2) := by
      unfold lowerC
      rw [mul_pow, pow_succ r (n + 1)]
      field_simp
    _ ≤ _ := by
      have hp := size_pos h
      have hd := defect h.2
      refine div_le_div₀ (by positivity) ?_ (pow_pos hp _) ?_
      · gcongr
      · gcongr

def energy (n : ℕ) (p : ℝ) (x : ℂ × ℂ) : ℝ := ‖dz (n + 1) id x‖ ^ p

lemma energy_lower (n : ℕ) {p : ℝ} (hp : 0 < p) (hk : 3 ≤ (↑(n + 1 : ℕ) : ℝ) * p)
    {x : ℂ × ℂ} {r : ℝ} (hr : 0 < r) (hq : r ≤ 1 / 4) (hx : x ∈ tube (belt r) r) :
    lowerC n ^ p / r ^ 3 ≤ energy n p x := by
  have hc := lowerC_pos n
  have he := Real.rpow_le_rpow (by positivity) (large_on_tube n hr hq hx) hp.le
  rw [Real.div_rpow hc.le (by positivity), ← Real.rpow_natCast_mul hr.le] at he
  apply le_trans _ he
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h := Real.rpow_le_rpow_of_exponent_ge hr (by linarith) hk
  simpa using h

lemma divergent (n : ℕ) {p : ℝ} (hp : 0 < p) (hk : 3 ≤ (↑(n + 1 : ℕ) : ℝ) * p) :
    ¬ IntegrableOn (energy n p) bidisk := by
  intro hi
  have hc := lowerC_pos n
  have hC : 0 < π ^ 2 * lowerC n ^ p := by positivity
  have ht := Integrable.tendsto_setIntegral_nhds_zero hi small_volume
  apply hC.not_ge
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with r hr hr'
  have hr : 0 < r := hr
  have hq : r < 1 / 4 := hr'
  rw [Measure.restrict_restrict_of_subset (tube_sub hr)]
  have hsmall := lt_of_le_of_lt (measure_mono (tube_sub hr)) bidisk_finite
  apply le_trans _ (setIntegral_mono_on (f := fun _ => lowerC n ^ p / r ^ 3)
    (integrableOn_const hsmall.ne) (hi.mono_set (tube_sub hr))
    (tube_meas (belt_meas _) _) fun _ hx => energy_lower n hp hk hr hq.le hx)
  rw [setIntegral_const, smul_eq_mul, belt_area hr hq.le]
  calc
    π ^ 2 * lowerC n ^ p ≤ π ^ 2 * lowerC n ^ p * (2 - 3 * r) :=
      le_mul_of_one_le_right hC.le (by linarith)
    _ = _ := by field_simp

/-! The complementary integrability estimate uses a dyadic decomposition
by the modulus of the denominator. -/

def rim (s : ℝ) : Set ℂ := disk \ ball 0 (1 - s)

lemma rim_meas (s : ℝ) : MeasurableSet (rim s) :=
  disk_open.measurableSet.diff measurableSet_ball

lemma rim_area {s : ℝ} (hs : 0 < s) : volume.real (rim s) ≤ 2 * s * π := by
  have u := area (by norm_num : (0 : ℝ) ≤ 1)
  rw [rim, disk, measureReal_sdiff (ball_subset_ball (by linarith : 1 - s ≤ 1))
    measurableSet_ball measure_ball_lt_top.ne, u]
  by_cases h : s ≤ 1
  · rw [area (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg s) Real.pi_pos.le]
  · have : volume.real (ball (0 : ℂ) (1 - s)) ≥ 0 := measureReal_nonneg
    nlinarith [Real.pi_pos]

def band (r : ℝ) : Set (ℂ × ℂ) := {x | x ∈ bidisk ∧ r ≤ size x ∧ size x < 3 * r}

lemma size_cont : Continuous size := by
  unfold size
  fun_prop

lemma band_meas (r : ℝ) : MeasurableSet (band r) :=
  bidisk_meas.inter ((isClosed_le continuous_const size_cont).measurableSet.inter
    (isOpen_lt size_cont continuous_const).measurableSet)

lemma band_sub (r : ℝ) : band r ⊆ bidisk := fun _ hx => hx.1

lemma cover : bidisk ⊆ ⋃ j : ℕ, band ((1 / 2 : ℝ) ^ j) := by
  intro x hx
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one (half_pos (size_pos hx))
    (by linarith [(size_bounds hx).2.2]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [pow_succ] at hj
  exact mem_iUnion.mpr ⟨j, hx, by linarith, by linarith [size_pos hx]⟩

lemma band_area {r : ℝ} (hr : 0 < r) : volume.real (band r) ≤ 54 * π ^ 2 * r ^ 3 := by
  have hs : 0 < 3 * r := by positivity
  have hsub : band r ⊆ tube (rim (3 * r)) (3 * r) := by
    intro x hx
    have ht := hx.2.2
    obtain ⟨hl, hd, _⟩ := size_bounds hx.1
    refine ⟨⟨hx.1.2, ?_⟩, lt_of_le_of_lt hd ht⟩
    rw [mem_ball, dist_zero_right]
    linarith
  have hm : volume (rim (3 * r)) < ∞ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
  have hf : volume (tube (rim (3 * r)) (3 * r)) ≠ ∞ := by
    rw [tube_volume (rim_meas _)]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne hm.ne
  apply le_trans (measureReal_mono hsub hf)
  rw [tube_real (rim_meas _) hs.le]
  apply le_trans (mul_le_mul_of_nonneg_left (rim_area hs) (by positivity))
  exact le_of_eq (by ring)

lemma dz_cont (n : ℕ) : ContinuousOn (dz (n + 1) id) bidisk := by
  have hc : ContinuousOn (fun x : ℂ × ℂ => zFormula n x.2 x.1) bidisk := by
    unfold zFormula
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => pow_ne_zero _ (denom hx.2 (inDisk.mp hx.1).le))
  exact hc.congr fun x hx => dz_formula n hx.1 hx.2

lemma upper_bound (n : ℕ) {r : ℝ} (hr : 0 < r) {x : ℂ × ℂ} (hx : x ∈ band r) :
    ‖dz (n + 1) id x‖ ≤ (2 * (n + 1).factorial : ℝ) / r ^ (n + 1) := by
  have hp := size_pos hx.1
  have ha := (size_bounds hx.1).1
  have hw := (inDisk.mp hx.1.2).le
  have hb : 1 - ‖x.2‖ ^ 2 ≤ 2 * size x := by nlinarith [sq_nonneg (1 - ‖x.2‖)]
  have hc : ‖x.2‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x.2) hw
  have hd := defect hx.1.2
  rw [formula_norm n hx.1]
  calc
    _ ≤ (n + 1).factorial * 1 * (2 * size x) / size x ^ (n + 2) := by gcongr
    _ = (2 * (n + 1).factorial : ℝ) / size x ^ (n + 1) := by
      rw [pow_succ (size x) (n + 1)]
      field_simp
    _ ≤ _ := by
      have := hx.2.1
      gcongr

def cap (n : ℕ) (p r : ℝ) : ℝ := (2 * (n + 1).factorial : ℝ) ^ p / r ^ ((↑(n + 1 : ℕ) : ℝ) * p)

lemma energy_upper (n : ℕ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (x : ℂ × ℂ) (hx : x ∈ band r) : ‖energy n p x‖ ≤ cap n p r := by
  have he := Real.rpow_le_rpow (norm_nonneg _) (upper_bound n hr hx) hp.le
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hr.le] at he
  rw [energy, Real.norm_of_nonneg (by positivity)]
  exact he

lemma band_int (n : ℕ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (energy n p) (band r) := by
  have hm := lt_of_le_of_lt (measure_mono (band_sub r)) bidisk_finite
  have hc : ContinuousOn (energy n p) (band r) :=
    ((dz_cont n).mono (band_sub r)).norm.rpow_const fun _ _ => Or.inr hp.le
  apply Integrable.mono' (integrableOn_const (C := cap n p r) hm.ne)
    (hc.aestronglyMeasurable (band_meas r))
  exact (ae_restrict_mem (band_meas r)).mono (energy_upper n hp hr)

lemma int_upper (n : ℕ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (∫ x in band r, ‖energy n p x‖) ≤
      54 * π ^ 2 * (2 * (n + 1).factorial : ℝ) ^ p * r ^ (3 - (↑(n + 1 : ℕ) : ℝ) * p) := by
  have hm := lt_of_le_of_lt (measure_mono (band_sub r)) bidisk_finite
  apply le_trans (setIntegral_mono_on (band_int n hp hr).norm (integrableOn_const hm.ne)
    (band_meas r) (energy_upper n hp hr))
  rw [setIntegral_const, smul_eq_mul]
  have hcap : 0 ≤ cap n p r := by unfold cap; positivity
  apply le_trans (mul_le_mul_of_nonneg_right (band_area hr) hcap)
  apply le_of_eq
  rw [cap, Real.rpow_sub hr, Real.rpow_ofNat]
  ring

lemma convergent (n : ℕ) {p : ℝ} (hp : 0 < p) (hk : (↑(n + 1 : ℕ) : ℝ) * p < 3) :
    IntegrableOn (energy n p) bidisk := by
  let q := 3 - (↑(n + 1 : ℕ) : ℝ) * p
  have hq : 0 < q := sub_pos.mpr hk
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg hhalf.le q)
    (Real.rpow_lt_one hhalf.le (by norm_num) hq)).mul_left
    (54 * π ^ 2 * (2 * (n + 1).factorial : ℝ) ^ p)
  refine IntegrableOn.mono_set (integrableOn_iUnion_of_summable_integral_norm
    (fun j => band_int n hp (pow_pos hhalf j)) ?_) cover
  apply Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) _ hs
  intro j
  rw [← Real.rpow_mul_natCast hhalf.le, mul_comm q, Real.rpow_natCast_mul hhalf.le]
  exact int_upper n hp (pow_pos hhalf j)

lemma finite_range (n : ℕ) (p : ℝ) (hp : 0 < p) :
    MemLp (dz (n + 1) id) (ENNReal.ofReal p) (volume.restrict bidisk) ↔
      (↑(n + 1 : ℕ) : ℝ) * p < 3 := by
  rw [← integrable_norm_rpow_iff ((dz_cont n).aestronglyMeasurable bidisk_meas)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact ⟨fun h => lt_of_not_ge fun he => divergent n hp he h, convergent n hp⟩

lemma no_top (n : ℕ) : ¬ MemLp (dz (n + 1) id) ∞ (volume.restrict bidisk) := by
  let : IsFiniteMeasure (volume.restrict bidisk) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact bidisk_finite⟩
  intro h
  have ht := (finite_range n 3 (by norm_num)).mp (h.mono_exponent le_top)
  push_cast at ht
  linarith [(show 0 ≤ (n : ℝ) by positivity)]

lemma no_extension (n : ℕ) :
    ¬ ∃ F : ℂ × ℂ → ℂ, ContinuousOn F (closure bidisk) ∧ EqOn F (dz (n + 1) id) bidisk := by
  rintro ⟨F, hF, he⟩
  obtain ⟨C, hC⟩ := bidisk_compact.exists_bound_of_continuousOn hF
  apply no_top n
  refine memLp_top_of_bound ((dz_cont n).aestronglyMeasurable bidisk_meas) C ?_
  filter_upwards [ae_restrict_mem bidisk_meas] with x hx
  rw [← he hx]
  exact hC x (subset_closure hx)


end Bidisk71455
end

open Bidisk71455

theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  refine ⟨⟨id, id_regular, id_holomorphic, ?_, id_biLip⟩, collision⟩
  rintro (_ | n) hk
  · exact (lt_irrefl 0 hk).elim
  · exact ⟨dbar_zero (n + 1), fun p hp => finite_range n p (by linarith),
      no_top n, no_extension n⟩

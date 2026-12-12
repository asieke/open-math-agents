import OMAStatements.S_mo_108398

/-!
# A Fourier level-set argument on the periodic cube

Source: https://mathoverflow.net/questions/108398
Credit: @asieke. This is a direct variant of the De Giorgi level-set
method mentioned in the source. Related work on Neumann conditions
is credited in the statement. Parseval on the torus uses Mathlib.

At step k we cut the spectrum at frequency 4^k. The support estimate
absorbs the entire low-frequency box. For the high frequencies the
weak gradient gains a factor 16^k in the quadratic form. To test the
equation, maximize a scalar quadratic over the interval [0,1].
The maximizer is the derivative of the smoothed truncation and the
quadratic remainder gives the weak chain rule in the mean.

For the obstruction, activate just four coordinates. Each dyadic block
has 16^k positive modes, each costing at most a constant times 4^k
under the Laplacian. Normalize each block to have equal value at zero.
Bessel's inequality then gives the critical square-root gain across
disjoint blocks.
-/

open Filter Topology MeasureTheory UnitAddTorus
open scoped Real ENNReal ComplexConjugate
open OMA.S_mo_108398
noncomputable section
namespace PeriodicEstimate

variable {d k n : ℕ} {f u v : X d → ℝ} {G H : OMA.S_mo_108398.Field d}
  {A : Tensor d} {a b l F h : ℝ} {S : Set (X d)} {M : ℕ → ℝ}

def sqMass (u : X d → ℝ) := ∫ x, u x ^ 2 ∂prob d

def gradMass (G : OMA.S_mo_108398.Field d) := ∑ i, sqMass (G i)

lemma sqMass_nonneg (u : X d → ℝ) : 0 ≤ sqMass u :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma diff_mem (hu : MemLp u 2 (prob d)) (i : Fin d) (n : ℕ) :
    MemLp (diff u i n) 2 (prob d) :=
  ((hu.comp_measurePreserving (measurePreserving_add_right (prob d) (shift i n))).sub hu).const_mul _

lemma diff_err (hu : Gradient u G) (i : Fin d) (n : ℕ) :
    Integrable (fun x => |diff u i n x - G i x|) (prob d) :=
  (((diff_mem hu.square i n).sub (hu.deriv i)).integrable (by norm_num)).abs

lemma gradMass_int (hu : Gradient u G) :
    Integrable (fun x => ∑ i, G i x ^ 2) (prob d) :=
  integrable_finsetSum _ (fun i _ => (hu.deriv i).integrable_sq)

lemma gradMass_eq (hu : Gradient u G) :
    gradMass G = ∫ x, ∑ i, G i x ^ 2 ∂prob d := by
  rw [integral_finsetSum _ (fun i _ => (hu.deriv i).integrable_sq)]
  rfl

abbrev Mode (d : ℕ) := Fin d → ℤ

def coef (u : X d → ℝ) (m : Mode d) : ℂ :=
  ∫ x, mFourier (-m) x * (u x : ℂ) ∂prob d

lemma unit_char (m : Mode d) (x : X d) : ‖mFourier m x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

lemma coef_bd (u : X d → ℝ) (m : Mode d) : ‖coef u m‖ ≤ ∫ x, |u x| ∂prob d := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, unit_char, one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]

lemma coef_int (hu : MemLp u 2 (prob d)) (m : Mode d) :
    Integrable (fun x => mFourier (-m) x * (u x : ℂ)) (prob d) := by
  have hi : Integrable (fun x => (u x : ℂ)) (prob d) := hu.ofReal.integrable (by norm_num)
  apply hi.norm.mono'
  · exact (mFourier (-m)).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
  filter_upwards with x
  simp only [norm_mul, unit_char, one_mul, le_refl]

lemma parseval (hu : MemLp u 2 (prob d)) :
    HasSum (fun m => ‖coef u m‖^2) (sqMass u) := by
  have h : MemLp (fun x => (u x : ℂ)) 2 (prob d) := hu.ofReal
  let w := h.toLp _
  have he : w =ᵐ[prob d] (fun x => (u x : ℂ)) := h.coeFn_toLp
  have hc (m : Mode d) : mFourierCoeff w m = coef u m := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, smul_eq_mul]
  have hp : (∫ x, ‖w x‖^2 ∂prob d) = sqMass u := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hp]
  simpa only [hc] using! hasSum_sq_mFourierCoeff w

lemma char_add (m : Mode d) (x y : X d) :
    mFourier m (x+y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma char_cancel (m : Mode d) (x : X d) :
    mFourier m x * mFourier (-m) x = 1 := by
  rw [← mFourier_add, add_neg_cancel, mFourier_zero]
  rfl

lemma char_shift (m : Mode d) (i : Fin d) (n : ℕ) :
    mFourier m (shift i n) = fourier (m i) ((((n : ℝ)+1)⁻¹ : ℝ) : UnitAddCircle) := by
  simp only [mFourier, shift, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj, fourier_eval_zero]

lemma coef_shift (u : X d → ℝ) (y : X d) (m : Mode d) :
    coef (fun x => u (x+y)) m = mFourier m y * coef u m := by
  unfold coef
  rw [← integral_add_right_eq_self (fun x => mFourier (-m) x * (u x : ℂ)) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [char_add]
  linear_combination -(mFourier (-m) x * (u (x+y) : ℂ)) * char_cancel m y

lemma coef_sub (hu : MemLp u 2 (prob d)) (hv : MemLp v 2 (prob d)) (m : Mode d) :
    coef (fun x => u x - v x) m = coef u m - coef v m := by
  simp only [coef, Complex.ofReal_sub, mul_sub]
  exact integral_sub (coef_int hu m) (coef_int hv m)

lemma coef_scale (a : ℝ) (u : X d → ℝ) (m : Mode d) :
    coef (fun x => a * u x) m = a * coef u m := by
  unfold coef
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul, mul_left_comm]

lemma inverse_lim :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · change ((n : ℝ) + 1)⁻¹ ≠ 0
    positivity

lemma char_deriv (m : Mode d) (i : Fin d) :
    Tendsto (fun n : ℕ => (((n : ℝ)+1 : ℝ) : ℂ) * (mFourier m (shift i n) - 1))
      atTop (𝓝 (2 * π * Complex.I * (m i : ℂ))) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_fourier 1 (m i) 0)).comp inverse_lim
  simp only [Function.comp_def, inv_inv, Complex.real_smul, zero_add,
    Complex.ofReal_one, div_one] at h
  simpa [char_shift] using h

lemma coef_diff (hu : MemLp u 2 (prob d)) (m : Mode d) (i : Fin d) (n : ℕ) :
    coef (diff u i n) m = (((n : ℝ)+1 : ℝ) : ℂ) * (mFourier m (shift i n) - 1) * coef u m := by
  have hs : MemLp (fun x => u (x+shift i n)) 2 (prob d) :=
    hu.comp_measurePreserving (measurePreserving_add_right (prob d) _)
  unfold diff
  rw [coef_scale, coef_sub hs hu, coef_shift]
  ring

lemma coef_grad (hu : Gradient u G) (m : Mode d) (i : Fin d) :
    coef (G i) m = 2 * π * Complex.I * (m i : ℂ) * coef u m := by
  have h : Tendsto (fun n => coef (diff u i n) m) atTop (𝓝 (coef (G i) m)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (hu.limit i)
    intro n
    rw [← coef_sub (diff_mem hu.square i n) (hu.deriv i)]
    exact coef_bd _ _
  apply tendsto_nhds_unique h
  simp_rw [coef_diff hu.square]
  exact (char_deriv m i).mul_const _

def weight (G : OMA.S_mo_108398.Field d) (m : Mode d) := ∑ i, ‖coef (G i) m‖^2

lemma weight_nonneg (G : OMA.S_mo_108398.Field d) (m : Mode d) : 0 ≤ weight G m :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma weight_sum (hu : Gradient u G) : HasSum (weight G) (gradMass G) :=
  hasSum_sum (f := fun i m => ‖coef (G i) m‖^2)
    (fun i _ => parseval (hu.deriv i))

lemma high (hu : Gradient u G) (m : Mode d) (i : Fin d) (ha : 0 ≤ a)
    (hi : a ≤ |(m i : ℝ)|) : a^2 * ‖coef u m‖^2 ≤ weight G m := by
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => ‖coef (G j) m‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [coef_grad hu, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ ha
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, Complex.norm_intCast]
  exact hi.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

lemma poincare (hu : Gradient u G) (hz : (∫ x, u x ∂prob d) = 0) :
    sqMass u ≤ gradMass G := by
  apply hasSum_le _ (parseval hu.square) (weight_sum hu)
  intro m
  by_cases hm : m = 0
  · have he : coef u 0 = 0 := by
      simp [coef, mFourier_zero, integral_complex_ofReal, hz]
    rw [hm, he, norm_zero, zero_pow (by decide)]
    exact weight_nonneg _ _
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  change m i ≠ 0 at hi
  have hn : (1 : ℝ) ≤ |(m i : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m i| by have := abs_pos.mpr hi; omega)
  simpa using high hu m i zero_le_one hn

def box (d k : ℕ) : Finset (Mode d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(4^k : ℤ)) (4^k-1))

lemma outside {m : Mode d} (hm : m ∉ box d k) :
    ∃ i, (4 : ℝ)^k ≤ |(m i : ℝ)| := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hm
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, ?_⟩
  exact_mod_cast (show (4 : ℤ)^k ≤ |m i| by
    have := le_abs_self (m i)
    have := neg_le_abs (m i)
    omega)

lemma scale_pos (d k : ℕ) : 0 < scale d k := by
  unfold scale
  positivity

lemma scale_next (d k : ℕ) : scale d (k+1) = scale d k * 2^d := by
  unfold scale
  rw [pow_succ _ (k+1), mul_assoc]

lemma box_card (d k : ℕ) :
    ((box d k).card : ℝ) = ((2 : ℝ) * (4 : ℝ)^k)^d := by
  have hin : (Finset.Icc (-(4^k : ℤ)) (4^k-1)).card = 2*4^k := by
    rw [Int.card_Icc]
    rw [show (4^k-1:ℤ)+1 - -(4^k : ℤ) = ((2*4^k : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  simp [box, Fintype.card_piFinset, hin]

lemma box_scale (d k : ℕ) : 2 * ((box d k).card : ℝ) ≤ scale d k ^ 2 := by
  have hh : ((2:ℝ)*4^k)^d = (2:ℝ)^d * (((2:ℝ)^d)^k) ^ 2 := by
    rw [mul_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  rw [box_card, hh, scale, pow_succ ((2:ℝ)^d) k, mul_pow, mul_pow]
  have h : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right
    (show 2*(2:ℝ)^d ≤ 2^2 * ((2:ℝ)^d)^2 by nlinarith)
    (sq_nonneg (((2:ℝ)^d)^k))]

lemma spectral (hu : Gradient u G)
    (hs : scale d k ^ 2 * (∫ x, |u x| ∂prob d)^2 ≤ sqMass u) :
    (16:ℝ)^k * sqMass u ≤ 2 * gradMass G := by
  let B := (16:ℝ)^k * (∫ x, |u x| ∂prob d)^2
  let L (m : Mode d) := if m ∈ box d k then B else 0
  have hl : HasSum L (((box d k).card : ℝ) * B) := by
    have hh : HasSum L (∑ m ∈ box d k, L m) :=
      hasSum_sum_of_ne_finset_zero (fun m hm => if_neg hm)
    have he : (∑ m ∈ box d k, L m) = ((box d k).card : ℝ) * B := by
      rw [Finset.sum_congr rfl (g := fun _ => B) (fun m hm => if_pos hm)]
      simp
    rwa [he] at hh
  have hb (m : Mode d) : (16:ℝ)^k * ‖coef u m‖^2 ≤ L m + weight G m := by
    by_cases hm : m ∈ box d k
    · rw [show L m = B from if_pos hm]
      apply le_add_of_le_of_nonneg _ (weight_nonneg _ _)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (coef_bd u m) _) (by positivity)
    · rw [show L m = 0 from if_neg hm, zero_add]
      obtain ⟨i, hi⟩ := outside hm
      have he : ((4:ℝ)^k)^2 = (16:ℝ)^k := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [← he]
      exact high hu m i (by positivity) hi
  have total := hasSum_le hb ((parseval hu.square).mul_left _) (hl.add (weight_sum hu))
  have hlow : 2 * (((box d k).card : ℝ) * B) ≤ (16:ℝ)^k * sqMass u := by
    dsimp only [B]
    have he := mul_le_mul_of_nonneg_right (box_scale d k) (sq_nonneg (∫ x, |u x| ∂prob d))
    have hi := mul_le_mul_of_nonneg_left (he.trans hs) (show (0:ℝ) ≤ 16^k by positivity)
    linarith only [hi]
  linarith only [total, hlow]

lemma cauchy {α : Type} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    (∫ x, p x * q x ∂μ)^2 ≤ (∫ x, p x^2 ∂μ) * (∫ x, q x^2 ∂μ) := by
  have ha : MemLp (fun x => |p x|) (ENNReal.ofReal 2) μ := by simpa using! hp.abs
  have hb : MemLp (fun x => |q x|) (ENNReal.ofReal 2) μ := by simpa using! hq.abs
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    ha hb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at he
  have hi : |∫ x, p x * q x ∂μ| ≤ ∫ x, |p x| * |q x| ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (μ := μ) (fun x => p x * q x)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hi.trans he) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h

lemma small_support (hu : Gradient u G) (hs : ∀ x ∉ S, u x = 0)
    (hsize : scale d k ^ 2 * (prob d).real S ≤ 1) :
    (16:ℝ)^k * sqMass u ≤ 2 * gradMass G := by
  have hc : MemLp (fun _ => (1 : ℝ)) 2 ((prob d).restrict S) := memLp_const _
  have hv : MemLp (fun x => |u x|) 2 ((prob d).restrict S) := (hu.square.restrict S).abs
  have h := cauchy hc hv
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, sq_abs] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, abs_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx]; norm_num)] at h
  apply spectral hu
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sqMass_nonneg _) hsize

lemma local_cauchy (hf : MemLp f 2 (prob d)) (hv : Gradient v H)
    (hs : ∀ x ∉ S, v x = 0) (hm : (∫ x in S, f x ^ 2 ∂prob d) ≤ F^2) :
    (∫ x, f x * v x ∂prob d)^2 ≤ F^2 * sqMass v := by
  have h := cauchy (hf.restrict S) (hv.square.restrict S)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, mul_zero])] at h
  exact h.trans (mul_le_mul hm (setIntegral_le_integral hv.square.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)
    (sq_nonneg _))

lemma square_estimate {p x y q : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    (he : p*x ≤ y) (hc : y^2 ≤ q^2*x) : p^2*x ≤ q^2 := by
  rcases hx.eq_or_lt with rfl|hx
  · simpa using sq_nonneg q
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hp hx.le) he _).trans hc

lemma weak_energy (hw : Weak l A f u G) (hv : Gradient v H)
    (he : ∀ᵐ x ∂prob d, l * (∑ i, H i x ^ 2) ≤ density A G H x) :
    l * gradMass H ≤ ∫ x, f x * v x ∂prob d := by
  obtain ⟨hi, h⟩ := hw.equation v H hv
  rw [← h, gradMass_eq hv, ← integral_const_mul]
  exact integral_mono_ae ((gradMass_int hv).const_mul _) hi he

lemma global_energy (hw : Weak l A f u G) (hf : sqMass f ≤ F^2) :
    l^2 * sqMass u ≤ F^2 := by
  have hh := weak_energy hw hw.solution (hw.elliptic.mono fun x hx => hx (fun j => G j x))
  apply square_estimate hw.positive.le (sqMass_nonneg _) ((mul_le_mul_of_nonneg_left
    (poincare hw.solution hw.centered) hw.positive.le).trans hh)
  exact (cauchy hw.source hw.solution.square).trans
    (mul_le_mul_of_nonneg_right hf (sqMass_nonneg _))

lemma local_energy (hw : Weak l A f u G) (hv : Gradient v H)
    (he : ∀ᵐ x ∂prob d, l * (∑ i, H i x ^ 2) ≤ density A G H x)
    (hs : ∀ x ∉ S, v x = 0) (hsize : scale d k ^ 2 * (prob d).real S ≤ 1)
    (hm : (∫ x in S, f x ^ 2 ∂prob d) ≤ F^2) :
    (l * 16^k)^2 * sqMass v ≤ (2*F)^2 := by
  have hl := hw.positive
  apply square_estimate (by positivity) (sqMass_nonneg _)
    (y := 2 * ∫ x, f x * v x ∂prob d)
  · have hh := mul_le_mul_of_nonneg_left (small_support hv hs hsize) hl.le
    linarith only [hh, weak_energy hw hv he]
  · rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (local_cauchy hw.source hv hs hm) (sq_nonneg _)

def slopeCut (h z : ℝ) := min 1 (max 0 (z/h))

def ramp (h z : ℝ) := slopeCut h z * z - h * (slopeCut h z)^2 / 2

lemma slope_range (h z : ℝ) : 0 ≤ slopeCut h z ∧ slopeCut h z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma ramp_zero (hh : 0 < h) (hz : a ≤ 0) : ramp h a = 0 := by
  have he : slopeCut h a = 0 := by
    rw [slopeCut, max_eq_left (div_nonpos_of_nonpos_of_nonneg hz hh.le), min_eq_right zero_le_one]
  simp [ramp, he]

lemma ramp_big (hh : 0 < h) (hz : h ≤ a) : h/2 ≤ ramp h a := by
  have he : slopeCut h a = 1 := min_eq_left
    (le_trans ((one_le_div hh).mpr hz) (le_max_right _ _))
  rw [ramp, he]
  linarith

lemma ramp_max (hh : 0 < h) (z w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w*z - h*w^2/2 + h*(slopeCut h z - w)^2/2 ≤ ramp h z := by
  have he : 0 ≤ (z - h*slopeCut h z) * (slopeCut h z - w) := by
    rcases le_total z 0 with hz|hz
    · rw [slopeCut, max_eq_left (div_nonpos_of_nonpos_of_nonneg hz hh.le),
        min_eq_right zero_le_one, mul_zero, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos hz (by linarith)
    rw [slopeCut, max_eq_right (div_nonneg hz hh.le)]
    rcases le_total z h with hz'|hz'
    · rw [min_eq_right ((div_le_one hh).mpr hz'), mul_div_cancel₀ _ hh.ne', sub_self, zero_mul]
    rw [min_eq_left ((one_le_div hh).mpr hz'), mul_one]
    exact mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hw')
  unfold ramp
  linarith only [he]

lemma ramp_size (hh : 0 < h) (ha : 0 ≤ a) (z : ℝ) :
    |ramp h (z-a)| ≤ |z| := by
  by_cases hz : z-a ≤ 0
  · rw [ramp_zero hh hz, abs_zero]
    exact abs_nonneg _
  obtain ⟨hw, hw'⟩ := slope_range h (z-a)
  have hn : 0 ≤ ramp h (z-a) := by
    have hi := ramp_max hh (z-a) 0 le_rfl zero_le_one
    nlinarith [mul_nonneg hh.le (sq_nonneg (slopeCut h (z-a)))]
  rw [abs_of_nonneg hn]
  apply le_trans _ (le_abs_self _)
  unfold ramp
  nlinarith [mul_nonneg hh.le (sq_nonneg (slopeCut h (z-a))),
    mul_le_of_le_one_left (le_of_not_ge hz) hw']

lemma ramp_remainder (hh : 0 < h) (hl : 0 < l) (x y z : ℝ) :
    |l * (ramp h y - ramp h x) - slopeCut h x * z| ≤
      |l * (y-x) - z| + (l⁻¹ / h) * z^2 := by
  obtain ⟨hx, hx'⟩ := slope_range h x
  obtain ⟨hy, hy'⟩ := slope_range h y
  have he := ramp_max hh x (slopeCut h y) hy hy'
  have hf := ramp_max hh y (slopeCut h x) hx hx'
  have blo (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
      |w * (l*(y-x)-z)| ≤ |l*(y-x)-z| := by
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_left (abs_nonneg _) hw'
  have hr : 0 ≤ l⁻¹ / h * z^2 := by positivity
  have hs : (slopeCut h y - slopeCut h x)*z -
      l*h*(slopeCut h x - slopeCut h y)^2/2 ≤ l⁻¹ / h * z^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hl hh)
    rw [show l*h*(l⁻¹ / h * z^2) = z^2 by field_simp]
    nlinarith only [sq_nonneg (z-l*h*(slopeCut h y - slopeCut h x)), sq_nonneg z]
  apply abs_le.mpr
  constructor
  · have hg := (abs_le.mp (blo _ hx hx')).1
    have hp := mul_nonneg hh.le (sq_nonneg (slopeCut h y - slopeCut h x))
    unfold ramp at hf ⊢
    linarith only [hg, mul_le_mul_of_nonneg_left hf hl.le, mul_nonneg hl.le hp, hr]
  · have hg := (abs_le.mp (blo _ hy hy')).2
    unfold ramp at he ⊢
    linarith only [hg, mul_le_mul_of_nonneg_left he hl.le, hs]

def trunc (u : X d → ℝ) (a h : ℝ) (x : X d) := ramp h (u x - a)

def clipped (u : X d → ℝ) (G : OMA.S_mo_108398.Field d) (a h : ℝ)
    (i : Fin d) (x : X d) := slopeCut h (u x-a) * G i x

lemma trunc_gradient (hu : Gradient u G) (ha : 0 ≤ a) (hh : 0 < h) :
    Gradient (trunc u a h) (clipped u G a h) := by
  have hm := hu.measurable
  have hv : Measurable (trunc u a h) := by
    unfold trunc ramp slopeCut
    fun_prop
  have hp : MemLp (trunc u a h) 2 (prob d) := by
    apply hu.square.mono hv.aestronglyMeasurable
    exact Eventually.of_forall (fun x => ramp_size hh ha (u x))
  have hq (i : Fin d) : MemLp (clipped u G a h i) 2 (prob d) := by
    have hw : Measurable (fun x => slopeCut h (u x-a)) := by
      unfold slopeCut
      fun_prop
    apply (hu.deriv i).mono (hw.aestronglyMeasurable.mul (hu.deriv i).aestronglyMeasurable)
    filter_upwards with x
    have hr := slope_range h (u x-a)
    change ‖slopeCut h (u x-a) * G i x‖ ≤ ‖G i x‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  refine ⟨hv, hp, hq, ?_⟩
  intro i
  have hzero : Tendsto (fun n : ℕ => ∫ x, |diff u i n x - G i x| ∂prob d) atTop (𝓝 0) :=
    hu.limit i
  have he := hzero.add (((inverse_lim.mono_right nhdsWithin_le_nhds).div_const h).mul_const
    (sqMass (G i)))
  rw [zero_div, zero_mul, add_zero] at he
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ he
  intro n
  have hi : Integrable (fun x => |diff (trunc u a h) i n x - clipped u G a h i x|) (prob d) :=
    (((diff_mem hp i n).sub (hq i)).integrable (by norm_num)).abs
  have hi' := (hu.deriv i).integrable_sq.const_mul (((n : ℝ)+1)⁻¹/h)
  unfold sqMass
  rw [← integral_const_mul, ← integral_add (diff_err hu i n) hi']
  apply integral_mono hi ((diff_err hu i n).add hi')
  intro x
  have hh' := ramp_remainder hh (show 0 < (n:ℝ)+1 by positivity)
    (u x-a) (u (x+shift i n)-a) (G i x)
  rw [sub_sub_sub_cancel_right] at hh'
  exact hh'

lemma clipped_form (A : Tensor d) (u : X d → ℝ) (G : OMA.S_mo_108398.Field d)
    (a h : ℝ) (x : X d) :
    density A G (clipped u G a h) x = slopeCut h (u x-a) * density A G G x := by
  unfold density form clipped
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma clipped_energy (hw : Weak l A f u G) (a h : ℝ) :
    ∀ᵐ x ∂prob d, l * (∑ i, clipped u G a h i x ^ 2) ≤ density A G (clipped u G a h) x := by
  filter_upwards [hw.elliptic] with x hx
  have he : l * (∑ i, G i x ^ 2) ≤ density A G G x := hx (fun j => G j x)
  have hl := hw.positive
  obtain ⟨hw0, hw1⟩ := slope_range h (u x-a)
  rw [clipped_form]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hw0)
  simp only [clipped, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm (slopeCut _ _) l]
  gcongr
  nlinarith

def above (u : X d → ℝ) (a : ℝ) := {x | a < u x}

lemma above_meas (hu : Measurable u) (a : ℝ) : MeasurableSet (above u a) :=
  measurableSet_lt measurable_const hu

lemma trunc_mass (hw : Weak l A f u G) (ha : 0 ≤ a) (hh : 0 < h)
    (hsize : scale d k ^ 2 * (prob d).real (above u a) ≤ 1)
    (hm : Profile f M) :
    (l * 16^k)^2 * sqMass (trunc u a h) ≤ (2*M k)^2 := by
  apply local_energy hw (trunc_gradient hw.solution ha hh)
    (clipped_energy hw a h) _ hsize
    ((hm k).2 _ (above_meas hw.solution.measurable a) hsize)
  intro x hx
  exact ramp_zero hh (sub_nonpos.mpr (le_of_not_gt hx))

lemma mass_to_size (hv : MemLp v 2 (prob d)) (hs : MeasurableSet S)
    (hb : 0 ≤ b) (hm : ∀ x ∈ S, b ≤ v x)
    (he : a^2 * sqMass v ≤ F^2) (hF : 0 < F)
    (hbal : a * b = scale d k * F) :
    scale d k ^ 2 * (prob d).real S ≤ 1 := by
  have hh : (prob d).real S * b^2 ≤ sqMass v := by
    have hh := setIntegral_mono_on (μ := prob d) (f := fun _ => b^2)
      (integrable_const _).integrableOn hv.integrable_sq.integrableOn hs
      (fun x hx => pow_le_pow_left₀ hb (hm x hx) 2)
    rw [setIntegral_const, smul_eq_mul] at hh
    exact hh.trans (setIntegral_le_integral hv.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hF 2)
  rw [mul_one]
  calc
    _ = (a*b)^2 * (prob d).real S := by rw [hbal]; ring
    _ = a^2 * ((prob d).real S * b^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans he

lemma step_pos (hm : Profile f M) (k : ℕ) : 0 < stepCost d M k :=
  div_pos (mul_pos (mul_pos (by norm_num) (scale_pos d _)) (hm k).1) (by positivity)

lemma improve (hw : Weak l A f u G) (ha : 0 ≤ a) (hm : Profile f M)
    (hs : scale d k ^ 2 * (prob d).real (above u a) ≤ 1) :
    scale d (k+1)^2 * (prob d).real (above u (a + stepCost d M k / l)) ≤ 1 := by
  have hl := hw.positive
  have hh := div_pos (step_pos hm k) hl
  have hF := (hm k).1
  apply mass_to_size (trunc_gradient hw.solution ha hh).square
    (above_meas hw.solution.measurable _) (half_pos hh).le _
    (trunc_mass hw ha hh hs hm) (by positivity)
  · unfold stepCost
    field_simp
    ring
  · intro x hx
    change a + stepCost d M k / l < u x at hx
    apply ramp_big hh
    linarith

def level (d : ℕ) (l F : ℝ) (M : ℕ → ℝ) (k : ℕ) :=
  (scale d 0 * F + ∑ j ∈ Finset.range k, stepCost d M j) / l

lemma level_start (hw : Weak l A f u G) (hF : 0 < F) (hf : sqMass f ≤ F^2) :
    scale d 0 ^ 2 * (prob d).real (above u (level d l F M 0)) ≤ 1 := by
  have hl := hw.positive
  have hx : 0 < level d l F M 0 := by
    simpa [level] using div_pos (mul_pos (scale_pos d 0) hF) hl
  apply mass_to_size hw.solution.square (above_meas hw.solution.measurable _) hx.le
    (fun _ hx => le_of_lt hx) (global_energy hw hf) hF
  simp [level, mul_div_cancel₀ _ hl.ne']

lemma level_pos (hl : 0 < l) (hF : 0 < F) (hm : Profile f M) (k : ℕ) :
    0 < level d l F M k := by
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (scale_pos d 0) hF)
    (Finset.sum_nonneg fun _ _ => (step_pos hm _).le)) hl

lemma level_next (d : ℕ) (l F : ℝ) (M : ℕ → ℝ) (k : ℕ) :
    level d l F M (k+1) = level d l F M k + stepCost d M k / l := by
  rw [level, Finset.sum_range_succ, ← add_assoc, add_div]
  rfl

lemma level_bound (hw : Weak l A f u G) (hF : 0 < F) (hf : sqMass f ≤ F^2)
    (hm : Profile f M) (k : ℕ) :
    scale d k ^ 2 * (prob d).real (above u (level d l F M k)) ≤ 1 := by
  induction k with
  | zero => exact level_start hw hF hf
  | succ k ih =>
    rw [level_next]
    exact improve hw (level_pos hw.positive hF hm k).le hm ih

lemma scale_lim (hd : 0 < d) : Tendsto (scale d) atTop atTop := by
  have h : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  exact ((tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)

lemma vanish (hd : 0 < d) (h : ∀ k, scale d k ^ 2 * (prob d).real S ≤ 1) :
    prob d S = 0 := by
  apply (measureReal_eq_zero_iff).mp
  by_contra hv
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
  have ha := (scale_lim hd).atTop_mul_const hp
  obtain ⟨k, hk, hk'⟩ := ((ha.eventually (eventually_gt_atTop 1)).and
    ((scale_lim hd).eventually (eventually_gt_atTop 1))).exists
  have he : scale d k ≤ scale d k ^ 2 := by nlinarith
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_right he hp.le).trans (h k)) hk

lemma upper (hd : 0 < d) (hw : Weak l A f u G) (hF : 0 < F) (hf : sqMass f ≤ F^2)
    (hm : Profile f M) (hs : Summable (stepCost d M)) :
    ∀ᵐ x ∂prob d, u x ≤ (scale d 0 * F + ∑' k, stepCost d M k) / l := by
  apply ae_iff.mpr
  apply vanish hd
  intro k
  apply le_trans _ (level_bound hw hF hf hm k)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_
  intro x hx
  apply lt_of_le_of_lt _ (lt_of_not_ge hx)
  exact div_le_div_of_nonneg_right
    (add_le_add_right (hs.sum_le_tsum _ (fun _ _ => (step_pos hm _).le)) _) hw.positive.le

lemma negative_gradient (hu : Gradient u G) : Gradient (-u) (-G) := by
  refine ⟨hu.measurable.neg, hu.square.neg, fun i => (hu.deriv i).neg, ?_⟩
  intro i
  apply (hu.limit i).congr
  intro n
  apply integral_congr_ae
  filter_upwards with x
  rw [← abs_neg]
  congr 1
  simp only [diff, Pi.neg_apply]
  ring

lemma negative (hw : Weak l A f u G) : Weak l A (-f) (-u) (-G) := by
  refine ⟨hw.positive, hw.elliptic, hw.source.neg, negative_gradient hw.solution, ?_, ?_⟩
  · simp [integral_neg, hw.centered]
  intro v H hv
  obtain ⟨hi, he⟩ := hw.equation v H hv
  have hh : density A (-G) H = fun x => -density A G H x := by
    funext x
    simp only [density, form, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul]
  rw [hh]
  refine ⟨hi.neg, ?_⟩
  simp only [integral_neg, he, Pi.neg_apply, neg_mul]

lemma profile_neg (hm : Profile f M) : Profile (-f) M := by
  intro k
  refine ⟨(hm k).1, fun S hS h => ?_⟩
  simpa only [Pi.neg_apply, neg_sq] using (hm k).2 S hS h

lemma universal (hd : 0 < d) (hw : Weak l A f u G) (hF : 0 < F) (hf : sqMass f ≤ F^2)
    (hm : Profile f M) (hs : Summable (stepCost d M)) :
    ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 * F + ∑' k, stepCost d M k) / l := by
  have hf' : sqMass (-f) ≤ F^2 := by simpa only [sqMass, Pi.neg_apply, neg_sq] using hf
  filter_upwards [upper hd hw hF hf hm hs,
    upper hd (negative hw) hF hf' (profile_neg hm) hs] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy, hx⟩

lemma geometric_control (hd : 0 < d) (hw : Weak l A f u G)
    (hF : 0 < F) (hf : sqMass f ≤ F^2) (hm : Profile f M) {B : ℝ}
    (hb : ∀ k, stepCost d M k ≤ 4*B*F*(1/2)^k) :
    ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 + 8 * B) * F / l := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_left (4*B*F)
  have hs := Summable.of_nonneg_of_le (fun k => (step_pos hm k).le) hb hg.summable
  have hh := hasSum_le hb hs.hasSum hg
  filter_upwards [universal hd hw hF hf hm hs] with x hx
  apply hx.trans
  apply div_le_div_of_nonneg_right _ hw.positive.le
  linarith only [hh]

lemma l2_control (hd : 0 < d) (hw : Weak l A f u G) (hF : 0 < F) (hf : sqMass f ≤ F^2)
    (hlow : d ≤ 3) :
    ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 + 8 * scale d 1) * F / l := by
  have hm : Profile f (fun _ => F) := by
    intro k
    refine ⟨hF, fun S _ _ => ?_⟩
    exact (setIntegral_le_integral hw.source.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)).trans hf
  apply geometric_control hd hw hF hf hm
  intro k
  have hs : scale d (k+1) = scale d 1 * ((2:ℝ)^d)^k := by
    unfold scale
    rw [mul_assoc, ← pow_add, show 1+1+k = k+1+1 by omega]
  have hh : (2:ℝ)^d/16 ≤ 1/2 := by
    have hi := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlow
    norm_num at hi
    linarith
  rw [stepCost, hs]
  calc
    _ = 4 * scale d 1 * F * ((2:ℝ)^d/16)^k := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _)
      (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _ _).le) hF.le)

lemma bounded_control (hd : 0 < d) (hw : Weak l A f u G)
    (hF : 0 < F) (hf : sqMass f ≤ F^2) (hb : ∀ᵐ x ∂prob d, |f x| ≤ F) :
    ∀ᵐ x ∂prob d, |u x| ≤ (scale d 0 + 8 * 2^d) * F / l := by
  have hm : Profile f (fun k => F / scale d k) := by
    intro k
    refine ⟨div_pos hF (scale_pos d k), fun S _ hS => ?_⟩
    have hh := setIntegral_mono_ae_restrict (s := S) hw.source.integrable_sq.integrableOn
      ((integrable_const (F^2)).integrableOn) (ae_restrict_of_ae (hb.mono fun x hx => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2))
    rw [setIntegral_const, smul_eq_mul] at hh
    apply hh.trans
    rw [div_pow, le_div_iff₀ (pow_pos (scale_pos _ _) _)]
    linarith only [mul_le_mul_of_nonneg_left hS (sq_nonneg F)]
  apply geometric_control hd hw hF hf hm
  intro k
  have hs := scale_pos d k
  rw [stepCost, scale_next]
  calc
    _ = 4 * 2^d * F * ((1:ℝ)/16)^k := by rw [div_pow, one_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/16 ≤ 1/2) _) (by positivity)

def laplace (d : ℕ) : Tensor d := fun _ i j => if i = j then 1 else 0

lemma laplace_form (x : X d) (z w : Fin d → ℝ) :
    form (laplace d) x z w = ∑ i, z i * w i := by
  simp [form, laplace]

def wave (m : Mode d) (z : ℂ) (x : X d) := (z * mFourier m x).re

def speed (m : Mode d) (i : Fin d) := 2 * π * Complex.I * (m i : ℂ)

def eigen (m : Mode d) : ℝ := ∑ i, (2 * π * (m i : ℝ))^2

def waveG (m : Mode d) (z : ℂ) (i : Fin d) := wave m (z * speed m i)

lemma wave_cont (m : Mode d) (z : ℂ) : Continuous (wave m z) :=
  Complex.continuous_re.comp (continuous_const.mul (mFourier m).continuous)

lemma wave_square (m : Mode d) (z : ℂ) : MemLp (wave m z) 2 (prob d) :=
  (memLp_const ‖z‖).mono' (wave_cont m z).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, unit_char, mul_one])

lemma wave_bd (m : Mode d) (z : ℂ) (x : X d) : |wave m z x| ≤ ‖z‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, unit_char, mul_one]

lemma wave_zero (m : Mode d) (z : ℂ) : wave m z 0 = z.re := by
  simp [wave, mFourier]

lemma wave_integral (m : Mode d) (z : ℂ) (hu : MemLp u 2 (prob d)) :
    (∫ x, wave m z x * u x ∂prob d) = (z * coef u (-m)).re := by
  have hi : Integrable (fun x => mFourier m x * (u x : ℂ)) (prob d) := by
    simpa only [neg_neg] using coef_int hu (-m)
  rw [coef, neg_neg, ← integral_const_mul]
  refine Eq.trans ?_ (integral_re (hi.const_mul z))
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc]
  change wave m z x * u x = (z * mFourier m x * (u x : ℂ)).re
  simp [wave]

lemma wave_center (m : Mode d) (hm : m ≠ 0) (z : ℂ) :
    (∫ x, wave m z x ∂prob d) = 0 := by
  have hi : MemLp (fun _ => (1:ℝ)) 2 (prob d) := memLp_const _
  have hg : Gradient (fun _ : X d => (1:ℝ)) 0 := by
    refine ⟨measurable_const, hi, fun _ => MemLp.zero, fun _ => ?_⟩
    simp [diff]
  obtain ⟨i, hh⟩ := Function.ne_iff.mp hm
  change m i ≠ 0 at hh
  have he := coef_grad hg (-m) i
  have hr : coef (fun _ : X d => (1:ℝ)) (-m) = 0 := by
    have hn : 2 * π * Complex.I * ((-m) i : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, Real.pi_ne_zero, hh]
    exact (mul_eq_zero.mp (he.symm.trans (by simp [coef]))).resolve_left hn
  simpa only [mul_one, hr, mul_zero, Complex.zero_re] using wave_integral m z hi

lemma wave_gradient (m : Mode d) (z : ℂ) : Gradient (wave m z) (waveG m z) := by
  refine ⟨(wave_cont m z).measurable, wave_square m z, fun _ => wave_square _ _, ?_⟩
  intro i
  let D (n : ℕ) := (((n : ℝ)+1 : ℝ) : ℂ) * (mFourier m (shift i n)-1)
  have hd : Tendsto D atTop (𝓝 (speed m i)) := char_deriv m i
  have he := ((hd.sub_const (speed m i)).const_mul z).norm
  rw [sub_self, mul_zero, norm_zero] at he
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ he
  intro n
  have hi : Integrable (fun x => |diff (wave m z) i n x - waveG m z i x|) (prob d) :=
    (((diff_mem (wave_square m z) i n).sub (wave_square m (z*speed m i))).integrable
      (by norm_num)).abs
  calc
    _ ≤ ∫ _ : X d, ‖z * (D n - speed m i)‖ ∂prob d := by
      apply integral_mono hi (integrable_const _)
      intro x
      have hh : diff (wave m z) i n x - waveG m z i x = wave m (z*(D n-speed m i)) x := by
        unfold diff waveG wave D
        rw [char_add]
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        ring
      dsimp only
      rw [hh]
      exact wave_bd _ _ _
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

lemma speed_sq (m : Mode d) (i : Fin d) :
    speed m i * speed (-m) i = (((2 * π * (m i : ℝ))^2 : ℝ) : ℂ) := by
  unfold speed
  simp only [Pi.neg_apply, Int.cast_neg]
  push_cast
  linear_combination -(2 * (π : ℂ) * (m i : ℂ))^2 * Complex.I_sq

lemma weak_wave (m : Mode d) (hm : m ≠ 0) (z : ℂ) :
    Weak 1 (laplace d) (wave m (z * eigen m)) (wave m z) (waveG m z) := by
  refine ⟨zero_lt_one, ?_, wave_square _ _, wave_gradient _ _, wave_center m hm z, ?_⟩
  · filter_upwards with x
    intro w
    simp [laplace_form, sq]
  intro v H hv
  have hi (i : Fin d) : Integrable (fun x => waveG m z i x * H i x) (prob d) :=
    (wave_square _ _).integrable_mul (hv.deriv i)
  have he : density (laplace d) (waveG m z) H = fun x => ∑ i, waveG m z i x * H i x := by
    funext x
    exact laplace_form x _ _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), wave_integral _ _ hv.square, eigen,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold waveG
  rw [wave_integral _ _ (hv.deriv i), coef_grad hv, ← speed_sq]
  change (z * speed m i * (speed (-m) i * coef v (-m))).re = _
  rw [mul_assoc, mul_assoc, mul_assoc]

lemma sum_gradient {ι : Type} (s : Finset ι) (U : ι → X d → ℝ)
    (D : ι → OMA.S_mo_108398.Field d) (h : ∀ j ∈ s, Gradient (U j) (D j)) :
    Gradient (fun x => ∑ j ∈ s, U j x) (fun i x => ∑ j ∈ s, D j i x) := by
  refine ⟨Finset.measurable_fun_sum _ (fun j hj => (h j hj).measurable),
    memLp_finsetSum _ (fun j hj => (h j hj).square),
    fun i => memLp_finsetSum _ (fun j hj => (h j hj).deriv i), ?_⟩
  intro i
  have ht := tendsto_finsetSum (f := fun j n => ∫ x, |diff (U j) i n x - D j i x| ∂prob d)
    (a := fun _ => 0) s (fun j hj => (h j hj).limit i)
  rw [Finset.sum_const_zero] at ht
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ ht
  intro n
  have hi (j : ι) (hj : j ∈ s) := diff_err (h j hj) i n
  have hu := memLp_finsetSum (f := U) s (fun j hj => (h j hj).square)
  have hv := memLp_finsetSum (f := fun j => D j i) s (fun j hj => (h j hj).deriv i)
  rw [← integral_finsetSum s hi]
  apply integral_mono (((diff_mem hu i n).sub hv).integrable (by norm_num)).abs
    (integrable_finsetSum s hi)
  intro x
  change |diff (fun y => ∑ j ∈ s, U j y) i n x - ∑ j ∈ s, D j i x| ≤ _
  unfold diff
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma sum_weak {ι : Type} (s : Finset ι) (P U : ι → X d → ℝ)
    (D : ι → OMA.S_mo_108398.Field d) (h : ∀ j ∈ s, Weak 1 (laplace d) (P j) (U j) (D j)) :
    Weak 1 (laplace d) (fun x => ∑ j ∈ s, P j x) (fun x => ∑ j ∈ s, U j x)
      (fun i x => ∑ j ∈ s, D j i x) := by
  refine ⟨zero_lt_one, ?_, memLp_finsetSum _ (fun j hj => (h j hj).source),
    sum_gradient s U D (fun j hj => (h j hj).solution), ?_, ?_⟩
  · filter_upwards with x
    intro w
    simp [laplace_form, sq]
  · rw [integral_finsetSum _ (fun j hj => (h j hj).solution.square.integrable (by norm_num))]
    exact Finset.sum_eq_zero fun j hj => (h j hj).centered
  intro v H hv
  have he : density (laplace d) (fun i x => ∑ j ∈ s, D j i x) H =
      fun x => ∑ j ∈ s, density (laplace d) (D j) H x := by
    funext x
    simp only [density, laplace_form, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hi (j : ι) (hj : j ∈ s) := ((h j hj).equation v H hv).1
  have hp (j : ι) (hj : j ∈ s) : Integrable (fun x => P j x * v x) (prob d) :=
    (h j hj).source.integrable_mul hv.square
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hi, integral_finsetSum _ hp]
  exact Finset.sum_congr rfl fun j hj => ((h j hj).equation v H hv).2

lemma wave_sum_mass {ι : Type} (s : Finset ι) (m : ι → Mode d) (z : ι → ℂ)
    (hinj : Set.InjOn m s) :
    sqMass (fun x => ∑ j ∈ s, wave (m j) (z j) x) ≤ ∑ j ∈ s, ‖z j‖^2 := by
  let U (x : X d) := ∑ j ∈ s, wave (m j) (z j) x
  have hu : MemLp U 2 (prob d) := memLp_finsetSum _ (fun j _ => wave_square (m j) (z j))
  have hneg : Set.InjOn (fun j => -m j) s :=
    fun _ hi _ hj he => hinj hi hj (neg_injective he)
  have hb : (∑ j ∈ s, ‖coef U (-m j)‖^2) ≤ sqMass U := by
    have hsum := (parseval hu).summable
    have he := hsum.sum_le_tsum (s.image (fun j => -m j)) (fun _ _ => sq_nonneg _)
    rwa [Finset.sum_image hneg, (parseval hu).tsum_eq] at he
  have hlt : sqMass U ≤ ∑ j ∈ s, ‖z j‖ * ‖coef U (-m j)‖ := by
    have he : sqMass U = ∫ x, ∑ j ∈ s, wave (m j) (z j) x * U x ∂prob d := by
      unfold sqMass
      simp only [← Finset.sum_mul, sq]
      rfl
    have hi (j : ι) (_ : j ∈ s) :
        Integrable (fun x => wave (m j) (z j) x * U x) (prob d) :=
      (wave_square _ _).integrable_mul hu
    rw [he, integral_finsetSum _ hi]
    apply Finset.sum_le_sum
    intro j _
    rw [wave_integral _ _ hu, ← norm_mul]
    exact Complex.re_le_norm _
  have hs := (pow_le_pow_left₀ (sqMass_nonneg U) hlt 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖z j‖) (fun j => ‖coef U (-m j)‖))
  have he := hs.trans (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change sqMass U ≤ _
  rcases (sqMass_nonneg U).eq_or_lt with hx|hx
  · rw [← hx]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sq] at he
  exact le_of_mul_le_mul_right he hx

def band (J : Finset (Fin d)) (k : ℕ) : Finset (Mode d) :=
  Fintype.piFinset (fun i => if i ∈ J then Finset.Ico (2^k : ℤ) (2^(k+1)) else {0})

lemma band_card {J : Finset (Fin d)} (hJ : J.card = 4) (k : ℕ) :
    (band J k).card = 16^k := by
  have he : (Finset.Ico (2^k : ℤ) (2^(k+1))).card = 2^k := by
    rw [Int.card_Ico, show (2:ℤ)^(k+1) - 2^k = ((2^k : ℕ) : ℤ) by
      rw [pow_succ]; push_cast; ring]
    exact Int.toNat_natCast _
  rw [band, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, he, Finset.card_singleton]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hJ, ← pow_mul,
    Nat.mul_comm, pow_mul]
  norm_num

lemma band_mem {m : Mode d} {J : Finset (Fin d)} {i : Fin d}
    (hm : m ∈ band J k) (hi : i ∈ J) :
    (2:ℤ)^k ≤ m i ∧ m i < (2:ℤ)^(k+1) := by
  simpa [hi] using (Fintype.mem_piFinset.mp hm i)

lemma band_sep {m : Mode d} {J : Finset (Fin d)} (hJ : J.card = 4)
    (hm : m ∈ band J k) (hn : m ∈ band J n) : k = n := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have h := band_mem hm hi
  have h' := band_mem hn hi
  rcases lt_trichotomy k n with hlt|h₀|hgt
  · exact False.elim ((not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hlt).trans
      h'.1)) h.2)
  · exact h₀
  · exact False.elim ((not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hgt).trans
      h.1)) h'.2)

lemma band_ne {m : Mode d} {J : Finset (Fin d)} (hJ : J.card = 4)
    (hm : m ∈ band J k) : m ≠ 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have hh := (band_mem hm hi).1
  rintro rfl
  change (2:ℤ)^k ≤ 0 at hh
  exact not_le_of_gt (by positivity) hh

def factor (d : ℕ) : ℝ := d * (4*π)^2

lemma factor_pos (hd : 0 < d) : 0 < factor d := by unfold factor; positivity

lemma band_eigen {m : Mode d} {J : Finset (Fin d)} (hm : m ∈ band J k) :
    eigen m ≤ factor d * 4^k := by
  have he (i : Fin d) : 0 ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ 2^(k+1) := by
    by_cases hi : i ∈ J
    · have hv := band_mem hm hi
      exact ⟨by exact_mod_cast (le_trans (by positivity : 0 ≤ (2:ℤ)^k) hv.1),
        by exact_mod_cast hv.2.le⟩
    · have hv : m i = 0 := by simpa [hi] using (Fintype.mem_piFinset.mp hm i)
      rw [hv, Int.cast_zero]
      exact ⟨le_rfl, by positivity⟩
  calc
    eigen m ≤ ∑ _i : Fin d, (2 * π * 2^(k+1))^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := he i
      exact pow_le_pow_left₀
        (mul_nonneg (by positivity) h.1) (mul_le_mul_of_nonneg_left h.2 (by positivity)) _
    _ = factor d * 4^k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_succ (2:ℝ) k, factor]
      have h : ((2:ℝ)^k)^2 = (4:ℝ)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [← h]
      ring

def amp (d p k : ℕ) : ℝ := 1 / ((p:ℝ) * factor d * 16^k)

lemma mode_cost {m : Mode d} {J : Finset (Fin d)} {p : ℕ}
    (hp : 0 < p) (hd : 0 < d) (hm : m ∈ band J k) :
    ‖(amp d p k : ℂ) * (eigen m : ℂ)‖^2 ≤ 1 / ((p:ℝ)^2 * 16^k) := by
  have hf := factor_pos hd
  have he : 0 ≤ eigen m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : 0 ≤ amp d p k := by unfold amp; positivity
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg he]
  apply le_trans (pow_le_pow_left₀ (mul_nonneg ha he)
    (mul_le_mul_of_nonneg_left (band_eigen hm) ha) 2)
  apply le_of_eq
  rw [amp, mul_pow, mul_pow, div_pow]
  have h : ((4:ℝ)^k)^2 = (16:ℝ)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [h]
  field_simp

abbrev Index (d : ℕ) := Σ _ : ℕ, Mode d

def tower (J : Finset (Fin d)) (p : ℕ) : Finset (Index d) :=
  (Finset.range (p^2)).sigma (band J)

lemma injective_bands {J : Finset (Fin d)} (hJ : J.card = 4) (p : ℕ) :
    Set.InjOn (fun j : Index d => j.2) (tower J p) := by
  rintro ⟨k, m⟩ hm ⟨n, t⟩ ht he
  change m = t at he
  subst t
  have hk : m ∈ band J k := (Finset.mem_sigma.mp hm).2
  have hn : m ∈ band J n := (Finset.mem_sigma.mp ht).2
  rw [band_sep hJ hk hn]

lemma tower_origin {J : Finset (Fin d)} {p : ℕ} (hp : 0 < p) (hd : 0 < d) (hJ : J.card = 4) :
    (∑ j ∈ tower J p, wave j.2 (amp d p j.1) 0) = (p : ℝ) / factor d := by
  have hf := factor_pos hd
  simp only [wave_zero, Complex.ofReal_re, tower, Finset.sum_sigma, Finset.sum_const,
    band_card hJ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he (k : ℕ) : (16:ℝ)^k * amp d p k = 1 / ((p:ℝ)*factor d) := by
    unfold amp
    field_simp
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  field_simp

lemma tower_energy {J : Finset (Fin d)} {p : ℕ} (hp : 0 < p) (hd : 0 < d) (hJ : J.card = 4) :
    sqMass (fun x => ∑ j ∈ tower J p, wave j.2 ((amp d p j.1 : ℂ) * (eigen j.2 : ℂ)) x) ≤ 1 := by
  apply (wave_sum_mass _ _ _ (injective_bands hJ p)).trans
  rw [tower, Finset.sum_sigma]
  calc
    _ ≤ ∑ _k ∈ Finset.range (p^2), 1 / (p:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply (Finset.sum_le_sum (s := band J k) (fun m hm => mode_cost hp hd hm)).trans
      rw [Finset.sum_const, band_card hJ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_eq (by field_simp)
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
      field_simp

lemma obstruction (hd : 4 ≤ d) (C : ℝ) :
    ∃ (f u : X d → ℝ) (G : OMA.S_mo_108398.Field d),
      Weak 1 (laplace d) f u G ∧ Continuous f ∧ Continuous u ∧
      sqMass f ≤ 1 ∧ 0 < prob d {x | C < |u x|} := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := 4) (by simpa using hd)
  have hdp : 0 < d := by omega
  obtain ⟨p, hp⟩ := exists_nat_gt (max 0 (C * factor d))
  have hp' : 0 < p := by exact_mod_cast ((le_max_left _ _).trans_lt hp)
  let P (j : Index d) := wave j.2 ((amp d p j.1 : ℂ) * (eigen j.2 : ℂ))
  let U (j : Index d) := wave j.2 (amp d p j.1)
  let D (j : Index d) := waveG j.2 (amp d p j.1)
  have hw (j : Index d) (hj : j ∈ tower J p) : Weak 1 (laplace d) (P j) (U j) (D j) :=
    weak_wave j.2 (band_ne hJ (Finset.mem_sigma.mp hj).2) _
  have hu : Continuous (fun x => ∑ j ∈ tower J p, U j x) :=
    continuous_finsetSum _ (fun _ _ => wave_cont _ _)
  have hf : Continuous (fun x => ∑ j ∈ tower J p, P j x) :=
    continuous_finsetSum _ (fun _ _ => wave_cont _ _)
  refine ⟨_, _, _, sum_weak _ _ _ _ hw, hf, hu, tower_energy hp' hdp hJ, ?_⟩
  apply IsOpen.measure_pos _ (isOpen_lt continuous_const hu.abs)
  refine ⟨0, ?_⟩
  change C < |∑ j ∈ tower J p, U j 0|
  apply lt_of_lt_of_le _ (le_abs_self _)
  change C < ∑ j ∈ tower J p, wave j.2 (amp d p j.1) 0
  rw [tower_origin hp' hdp hJ, lt_div_iff₀ (factor_pos hdp)]
  exact (le_max_right _ _).trans_lt hp


end PeriodicEstimate
end

open PeriodicEstimate

theorem OMA.solution : type_of% @OMA.S_mo_108398.main := by
  intro d hd
  refine ⟨?_, fun h C => obstruction h C⟩
  intro l A f u G hw F hF hf
  exact ⟨fun _ hm hs => universal hd hw hF hf hm hs,
    l2_control hd hw hF hf, bounded_control hd hw hF hf⟩

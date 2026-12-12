import OMAStatements.S_mo_109443

/-!
# Quantitative Gaussian expansion of a radial oscillatory distribution

Source: https://mathoverflow.net/questions/109443
Credit: @asieke. See A. Miyachi, On some singular Fourier multipliers,
for related asymptotic results. The polynomial step uses Bernstein's
binomial weights.

With x the squared frequency norm, change variables to z = exp(-x/R).
The mean R(1-z) lies between zx and x. The variance of the scaled
binomial at degree R³ is at most x/R². These two bounds yield a
polynomially weighted estimate on the whole frequency space.
Multiplying the polynomial by z removes its constant term, so all
Fourier transforms in the approximant are ordinary Gaussians.
-/

open MeasureTheory Filter Topology Polynomial Finset
open scoped FourierTransform SchwartzMap Real unitInterval
open OMA.S_mo_109443

noncomputable section
namespace GaussianExpansion

variable {d R M : ℕ} {α t x y u v r : ℝ}

lemma phase_unit (α t x : ℝ) : ‖phase α t x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma chord (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a:ℂ)) - Complex.exp (Complex.I * (b:ℂ))‖ ≤ |a-b| := by
  have h : Complex.exp (Complex.I * (a:ℂ)) - Complex.exp (Complex.I * (b:ℂ)) =
      Complex.exp (Complex.I * (b:ℂ)) *
        (Complex.exp (Complex.I * ((a-b:ℝ):ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, Complex.ofReal_sub]
    ring_nf
  rw [h,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma phase_bound (α t x y : ℝ) :
    ‖phase α t x - phase α t y‖ ≤ |t| * |x^α-y^α| := by
  simpa only [phase, ← mul_sub, abs_mul] using chord (t*x^α) (t*y^α)

lemma frac_holder (ha : 0 < α) (hb : α ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x^α-y^α| ≤ |x-y|^α := by
  have hu : x ≤ y + |x-y| := by linarith [le_abs_self (x-y)]
  have hv : y ≤ x + |x-y| := by linarith [neg_le_abs (x-y)]
  have h := (Real.rpow_le_rpow hx hu ha.le).trans
    (Real.rpow_add_le_add_rpow hy (abs_nonneg _) ha.le hb)
  have h' := (Real.rpow_le_rpow hy hv ha.le).trans
    (Real.rpow_add_le_add_rpow hx (abs_nonneg _) ha.le hb)
  exact abs_le.2 ⟨by linarith,by linarith⟩

def weight (α x : ℝ) := (1+x)^⌈α⌉₊

lemma weight_ge (α : ℝ) (hx : 0 ≤ x) : 1 ≤ weight α x :=
  one_le_pow₀ (le_add_of_nonneg_right hx)

lemma power_weight (ha : 0 ≤ α) (hx : 0 ≤ x) : x^α ≤ weight α x := by
  unfold weight
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow hx (by linarith : x ≤ 1+x) ha).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _))

lemma high_lip (ha : 1 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvx : v ≤ x)
    (h : |u-v| ≤ 1) : |u^α-v^α| ≤ α * weight α x * |u-v| := by
  have hx := hv.trans hvx
  have hd (z : ℝ) : HasDerivAt (fun z : ℝ => z^α) (α*z^(α-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr ha)
  have hb (z : ℝ) (hz : z ∈ Set.Icc 0 (1+x)) :
      ‖deriv (fun z : ℝ => z^α) z‖ ≤ α * weight α x := by
    rw [(hd z).deriv,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _))]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold weight
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hz.1 hz.2 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.le_ceil α]))
  have hu' : u ≤ 1+x := by linarith [le_abs_self (u-v)]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) (1+x)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd z).differentiableAt) hb (show v ∈ Set.Icc 0 (1+x) from ⟨hv,by linarith⟩)
      (show u ∈ Set.Icc 0 (1+x) from ⟨hu,hu'⟩)

def cost (α t : ℝ) := 2 + |t| * (1+α)

lemma cost_pos (ha : 0 < α) (t : ℝ) : 0 < cost α t := by unfold cost; positivity

lemma phase_holder (ha : 0 < α) (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvx : v ≤ x) :
    ‖phase α t u - phase α t v‖ ≤ cost α t * weight α x * |u-v| ^ min α 1 := by
  have hw := weight_ge α (hv.trans hvx)
  have hc : 2 ≤ cost α t := le_add_of_nonneg_right (by positivity)
  have hh : cost α t ≤ cost α t * weight α x := le_mul_of_one_le_right (by linarith) hw
  rcases le_total 1 |u-v| with h|h
  · refine (norm_sub_le _ _).trans ?_
    rw [phase_unit,phase_unit,one_add_one_eq_two]
    exact hc.trans (hh.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow h (le_min ha.le zero_le_one))))
  refine (phase_bound α t u v).trans ?_
  rcases le_total α 1 with hi|hi
  · rw [min_eq_left hi]
    have ht : |t| ≤ cost α t := by unfold cost; nlinarith [abs_nonneg t]
    exact mul_le_mul (ht.trans hh) (frac_holder ha hi hu hv)
      (abs_nonneg _) (by linarith)
  · rw [min_eq_right hi,Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left (high_lip hi hu hv hvx h) (abs_nonneg t)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    have ht : |t| * α ≤ cost α t := by unfold cost; nlinarith [abs_nonneg t]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by linarith))
      (abs_nonneg _)

lemma scaled_power (ha : 0 < α) (hr : 0 < r) (a : ℝ) :
    |a| ^ min α 1 ≤ (1 + (r*a)^2) / r ^ min α 1 := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hr _), mul_comm,
    ← Real.mul_rpow hr.le (abs_nonneg _), show r * |a| = |r*a| by rw [abs_mul,abs_of_pos hr]]
  rcases le_total |r*a| 1 with h|h
  · exact (Real.rpow_le_one (abs_nonneg _) h (le_min ha.le zero_le_one)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have hh := Real.rpow_le_rpow_of_exponent_le h
      (show min α 1 ≤ (2:ℝ) by exact (min_le_right _ _).trans (by norm_num))
    rw [Real.rpow_two,sq_abs] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)

lemma node_bound (ha : 0 < α) (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvx : v ≤ x)
    (hr : 0 < r) :
    ‖phase α t u - phase α t v‖ ≤
    (cost α t * weight α x / r ^ min α 1) * (1+(r*(u-v))^2) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (phase_holder ha t hu hv hvx).trans
    (mul_le_mul_of_nonneg_left (scaled_power ha hr _)
      (mul_nonneg (cost_pos ha _).le (zero_le_one.trans (weight_ge _ (hv.trans hvx)))))

def coord (r x : ℝ) := Real.exp (-(x/r))

def point (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) : unitInterval :=
  ⟨coord r x,(Real.exp_pos _).le,Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hx hr.le))⟩

lemma bias_le (hr : 0 < r) (x : ℝ) : r*(1-coord r x) ≤ x := by
  rw [← le_div_iff₀' hr]
  unfold coord
  linarith [Real.one_sub_le_exp_neg (x/r)]

lemma bias_ge (hr : 0 < r) (x : ℝ) : coord r x * x ≤ r*(1-coord r x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/r)) (Real.exp_pos (-(x/r))).le
  rw [← Real.exp_add, neg_add_cancel,Real.exp_zero,mul_add,mul_one,← mul_div_assoc] at h
  rw [← div_le_iff₀' hr]
  unfold coord
  linarith

lemma bias_power (hr : 0 < r) (hx : 0 ≤ x) (ha : 0 < α) :
    |(r*(1-coord r x))^α - x^α| ≤ α * weight α x * x / r := by
  have hz := (point r x hr hx).2.2
  have h₀ : 0 ≤ coord r x := (Real.exp_pos _).le
  have h₁ : 0 ≤ r*(1-coord r x) := mul_nonneg hr.le (sub_nonneg.2 hz)
  have hb := Real.rpow_le_rpow h₁ (bias_le hr x) ha.le
  have hc := Real.rpow_le_rpow (mul_nonneg h₀ hx) (bias_ge hr x) ha.le
  rw [Real.mul_rpow h₀ hx] at hc
  rw [abs_of_nonpos (sub_nonpos.2 hb),neg_sub]
  have hh : 1 - (coord r x)^α ≤ x/r * α := by
    rw [coord, ← Real.exp_mul,neg_mul]
    linarith [Real.one_sub_le_exp_neg (x/r * α)]
  calc
    _ ≤ x^α - (coord r x)^α * x^α := sub_le_sub_left hc _
    _ = (1-(coord r x)^α)*x^α := by ring
    _ ≤ x/r * α * weight α x :=
        mul_le_mul hh (power_weight ha.le hx) (Real.rpow_nonneg hx _) (by positivity)
    _ = _ := by ring

lemma coord_error (hr : 1 ≤ r) (hx : 0 ≤ x) (ha : 0 < α) (t : ℝ) :
    ‖(coord r x : ℂ) * phase α t (r*(1-coord r x)) - phase α t x‖ ≤
      (1+|t| * α) * (weight α x * (1+x)) / r^min α 1 := by
  have hr' := zero_lt_one.trans_le hr
  have hw := weight_ge α hx
  have hz : coord r x ≤ 1 := (point r x hr' hx).2.2
  let φ := phase α t (r*(1-coord r x))
  have hem : ‖(coord r x : ℂ)*φ - φ‖ ≤ x/r := by
    rw [← sub_one_mul,norm_mul,phase_unit,mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hz),neg_sub]
    exact (le_div_iff₀' hr').2 (bias_le hr' x)
  refine (norm_sub_le_norm_sub_add_norm_sub _ φ _).trans ?_
  refine (add_le_add hem ((phase_bound α t _ _).trans
    (mul_le_mul_of_nonneg_left (bias_power hr' hx ha) (abs_nonneg _)))).trans ?_
  have hp : r^min α 1 ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (min_le_right α 1)
  have hw' : 0 ≤ weight α x := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hr'.le
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hx,mul_nonneg
    (mul_nonneg (abs_nonneg t) ha.le) hw']

def node {M : ℕ} (r : ℝ) (k : Fin (M+1)) := r * (1-(bernstein.z k : ℝ))

lemma eval_data (α t : ℝ) (R : ℕ) (z : unitInterval) :
    (dataPoly α t R).eval ((z:ℝ):ℂ) =
      ∑ k : Fin (R^3+1), (bernstein (R^3) k z : ℂ) * phase α t (node (R:ℝ) k) := by
  rw [dataPoly,eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,
    bernstein_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_natCast,node,bernstein.z]
  ring

lemma second_moment (hR : 0 < R) (z : unitInterval) :
    (∑ k : Fin (R^3+1), bernstein (R^3) k z *
      (1 + ((R:ℝ)*(node (R:ℝ) k - (R:ℝ)*(1-z)))^2)) =
        1 + (R:ℝ) * z * (1-z) := by
  have h (k : Fin (R^3+1)) :
      bernstein (R^3) k z * (1 + ((R:ℝ)*(node (R:ℝ) k - (R:ℝ)*(1-z)))^2) =
        bernstein (R^3) k z + (R:ℝ)^4 * (((z:ℝ) - bernstein.z k)^2 * bernstein (R^3) k z) := by
    unfold node
    ring
  simp_rw [h]
  rw [sum_add_distrib, bernstein.probability, ← mul_sum, bernstein.variance (by positivity)]
  push_cast
  field_simp

lemma bernstein_error (hR : 0 < R) (ha : 0 < α) (t : ℝ) (z : unitInterval)
    (hz : (R:ℝ)*(1-z) ≤ x) :
    ‖(dataPoly α t R).eval ((z:ℝ):ℂ) - phase α t ((R:ℝ)*(1-z))‖ ≤
      cost α t * (weight α x * (1+x)) / (R:ℝ)^min α 1 := by
  let v := (R:ℝ)*(1-z)
  have hv : 0 ≤ v := mul_nonneg (by positivity) (sub_nonneg.2 z.2.2)
  have hx := hv.trans hz
  let C := cost α t * weight α x / (R:ℝ)^min α 1
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (cost_pos ha t).le
    (zero_le_one.trans (weight_ge _ hx))) (by positivity)
  have hh : (∑ k : Fin (R^3+1), (bernstein (R^3) k z : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,bernstein.probability,Complex.ofReal_one]
  rw [eval_data]
  have he : phase α t v =
      ∑ k : Fin (R^3+1), (bernstein (R^3) k z : ℂ) * phase α t v := by
    rw [← sum_mul, hh, one_mul]
  change ‖_ - phase α t v‖ ≤ _
  rw [he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let w (k : Fin (R^3+1)) := bernstein (R^3) k z * (1+((R:ℝ)*(node (R:ℝ) k-v))^2)
  refine le_trans (b := ∑ k : Fin (R^3+1), C * w k) (sum_le_sum fun k _ => ?_) ?_
  · rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bernstein_nonneg]
    have hu : 0 ≤ node (R:ℝ) k := mul_nonneg (by positivity)
      (sub_nonneg.2 (bernstein.z k).2.2)
    dsimp only [w]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (node_bound ha t hu hv hz (by positivity)) bernstein_nonneg
  · rw [← mul_sum, show (∑ k, w k) = 1+(R:ℝ)*z*(1-z) from second_moment hR z]
    have h : (R:ℝ)*z*(1-z) ≤ x := by
      rw [mul_right_comm]
      exact (mul_le_of_le_one_right hv z.2.2).trans hz
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h 1) hC).trans_eq (by unfold C; ring)

def approximation (α t : ℝ) (R : ℕ) (x : ℝ) : ℂ :=
  (coord (R:ℝ) x : ℂ) * (dataPoly α t R).eval (coord (R:ℝ) x : ℂ)

lemma approx_error (hR : 0 < R) (hx : 0 ≤ x) (ha : 0 < α) (t : ℝ) :
    ‖approximation α t R x - phase α t x‖ ≤
      (3+|t| * (1+2*α)) * (1+x)^(⌈α⌉₊ + 1) / (R:ℝ)^(min α 1) := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  let z := point (R:ℝ) x (by positivity) hx
  have he := bernstein_error hR ha t z (bias_le (by positivity) x)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (((z:ℝ):ℂ) * phase α t ((R:ℝ)*(1-z))) _).trans ?_
  refine (add_le_add (le_trans ?_ he) (coord_error hr hx ha t)).trans_eq ?_
  · change ‖((z:ℝ):ℂ) * _ - ((z:ℝ):ℂ) * _‖ ≤ _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) z.2.2
  · unfold cost weight
    rw [pow_succ]
    ring

lemma degree_data (α t : ℝ) (R : ℕ) :
    (dataPoly α t R).natDegree ≤ R^3 := by
  unfold dataPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (natDegree_mul_le).trans ?_
  refine (Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans ?_
  rw [natDegree_X_pow,natDegree_pow]
  have h : (1-X:ℂ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le (1:ℂ[X]) X)
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans ?_
  rw [mul_one, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]

lemma data_range (α t : ℝ) (R : ℕ) (z : ℂ) :
    (dataPoly α t R).eval z =
    ∑ j ∈ range (R^3+1), (dataPoly α t R).coeff j * z^j := by
  rw [eval_eq_sum_range]
  refine sum_subset (range_mono (Nat.succ_le_succ (degree_data α t R))) fun j _ hj => ?_
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.1 (mt mem_range.mpr hj))),zero_mul]

def wave (b : ℝ) (ξ : E d) := Complex.exp (-(b:ℂ) * (‖ξ‖:ℂ)^2)

lemma wave_power (R j : ℕ) (ξ : E d) :
    (coord (R:ℝ) (‖ξ‖^2) : ℂ) * (coord (R:ℝ) (‖ξ‖^2) : ℂ)^j =
      wave (((j:ℝ)+1)/R) ξ := by
  rw [coord, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, wave]
  push_cast
  congr 1
  ring

lemma approx_sum (α t : ℝ) (R : ℕ) (ξ : E d) :
    approximation α t R (‖ξ‖^2) =
      ∑ j ∈ range (R^3+1), (dataPoly α t R).coeff j * wave (((j:ℝ)+1)/R) ξ := by
  rw [approximation,data_range,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,wave_power]

lemma wave_int {b : ℝ} (hb : 0 < b) : Integrable (wave (d:=d) b) volume := by
  unfold wave
  simpa only [zero_mul, add_zero] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V:=E d) (b:=(b:ℂ)) (by simpa) 0 (0 : E d)

lemma gauss_int {b : ℝ} (hb : 0 < b) : Integrable (gaussian (d:=d) b) volume := by
  have h : gaussian (d:=d) b = fun x : E d =>
      ((π:ℂ) / (b:ℂ)) ^ ((d:ℂ) / 2) * wave (π^2/b) x := by
    ext1 x
    unfold gaussian wave
    push_cast
    ring_nf
  rw [h]
  exact (wave_int (by positivity : 0 < π^2/b)).const_mul _

lemma gauss_fourier {b : ℝ} (hb : 0 < b) :
    gaussian (d:=d) b = 𝓕 (wave (d:=d) b) := by
  ext1 x
  unfold wave
  simpa only [gaussian, E, finrank_euclideanSpace_fin] using
    (fourier_gaussian_innerProductSpace (b:=(b:ℂ)) (by simpa) x).symm

lemma test_int {g : E d → ℂ} (hg : Integrable g volume) (f : 𝓢(E d, ℂ)) :
    Integrable (fun x => g x * f x) volume :=
  hg.mul_bdd f.continuous.aestronglyMeasurable
    (Eventually.of_forall (f.norm_le_seminorm ℝ))

lemma pairing {b : ℝ} (hb : 0 < b) (f : 𝓢(E d, ℂ)) :
    (∫ x, gaussian b x * f x) = ∫ ξ, wave b ξ * (𝓕 f) ξ := by
  rw [gauss_fourier hb,SchwartzMap.fourier_coe]
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E d))
      Real.continuous_fourierChar continuous_inner (wave_int hb) (f.integrable (μ:=volume)))

lemma finite_pair (hR : 0 < R) (α t : ℝ) (f : 𝓢(E d, ℂ)) (g : ℝ → E d → ℂ)
    (hg : ∀ b, 0 < b → Integrable (g b) volume) :
    Integrable (fun x => (∑ j ∈ range (R^3+1), (dataPoly α t R).coeff j *
      g (((j:ℝ)+1)/R) x) * f x) volume ∧
    (∫ x, (∑ j ∈ range (R^3+1), (dataPoly α t R).coeff j * g (((j:ℝ)+1)/R) x) * f x) =
    ∑ j ∈ range (R^3+1), (dataPoly α t R).coeff j * ∫ x, g (((j:ℝ)+1)/R) x * f x := by
  have hi (j : ℕ) (_ : j ∈ range (R^3+1)) : Integrable (fun x =>
      (dataPoly α t R).coeff j * (g (((j:ℝ)+1)/R) x * f x)) volume :=
    (test_int (hg _ (by positivity)) f).const_mul _
  simp_rw [sum_mul, mul_assoc]
  exact ⟨integrable_finsetSum _ hi, by rw [integral_finsetSum _ hi]; simp_rw [integral_const_mul]⟩

lemma sample_eq (hR : 0 < R) (α t : ℝ) (f : 𝓢(E d, ℂ)) :
    Integrable (fun x => kernel α t R x * f x) volume ∧
    Integrable (fun ξ => approximation α t R (‖ξ‖^2) * (𝓕 f) ξ) volume ∧
    sample α t R f = ∫ ξ, approximation α t R (‖ξ‖^2) * (𝓕 f) ξ := by
  have h₁ := finite_pair hR α t f gaussian (fun _ => gauss_int)
  have h₂ := finite_pair hR α t (𝓕 f) wave (fun _ => wave_int)
  refine ⟨h₁.1,?_,?_⟩
  · simp_rw [approx_sum]
    exact h₂.1
  · unfold sample kernel
    simp_rw [approx_sum]
    rw [h₁.2,h₂.2]
    exact sum_congr rfl fun j _ => congrArg _ (pairing (by positivity) f)

lemma target_int (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) :
    Integrable (fun ξ => phase α t (‖ξ‖^2) * (𝓕 f) ξ) volume := by
  have hc : Continuous (fun ξ : E d => phase α t (‖ξ‖^2)) := by
    unfold phase
    fun_prop (disch := exact ha.le)
  exact (𝓕 f).integrable.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (phase_unit α t (‖ξ‖^2)).le)

lemma weight_int (f : 𝓢(E d, ℂ)) (n : ℕ) :
    Integrable (fun ξ => (1+‖ξ‖^2)^n * ‖f ξ‖) volume := by
  simp_rw [add_pow,one_pow,one_mul,← pow_mul,sum_mul]
  refine integrable_finsetSum _ fun k _ => ?_
  simp_rw [mul_right_comm _ _ ‖f _‖]
  exact (f.integrable_pow_mul volume (2*(n-k))).mul_const _

lemma estimate (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) (hR : 0 < R) :
    ‖sample α t R f - target α t f‖ ≤ errorConstant α t f / (R:ℝ)^min α 1 := by
  obtain ⟨_,hi,he⟩ := sample_eq hR α t f
  rw [he,target,← integral_sub hi (target_int ha t f)]
  have h := ((weight_int (𝓕 f) (⌈α⌉₊ + 1)).const_mul
    (3+|t| * (1+2*α))).div_const ((R:ℝ)^min α 1)
  refine (norm_integral_le_of_norm_le h (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [← sub_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_right (approx_error hR (sq_nonneg _) ha t)
      (norm_nonneg _)).trans_eq ?_
    ring
  · rw [integral_div,integral_const_mul,errorConstant]

lemma convergence (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) :
    Tendsto (fun R : ℕ => sample α t R f) atTop (𝓝 (target α t f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_rpow_atTop (lt_min ha zero_lt_one)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (ht.const_div_atTop (errorConstant α t f))
  filter_upwards [eventually_gt_atTop 0] with R hR using estimate ha t f hR

lemma dyadic (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) :
    Summable (fun j : ℕ => ‖sample α t (2^j) f - target α t f‖) := by
  have hh : 1 < (2:ℝ)^min α 1 := Real.one_lt_rpow one_lt_two (lt_min ha zero_lt_one)
  have hg := summable_geometric_of_lt_one (inv_nonneg.2 (zero_le_one.trans hh.le))
    (inv_lt_one_of_one_lt₀ hh)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (hg.mul_left (errorConstant α t f))
  refine (estimate ha t f (by positivity : 0 < (2:ℕ)^j)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,inv_pow]

lemma absolute (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) :
    Summable (fun j => ‖block α t f j‖) := by
  have h := dyadic ha t f
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (((summable_nat_add_iff 1).2 h).add h)
  exact norm_sub_le_norm_sub_add_norm_sub _ (target α t f) _ |>.trans_eq
    (by rw [norm_sub_rev (target α t f)])

lemma series (ha : 0 < α) (t : ℝ) (f : 𝓢(E d, ℂ)) :
    sample α t 1 f + ∑' j, block α t f j = target α t f := by
  have h : HasSum (block α t f) (target α t f - sample α t 1 f) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (absolute ha t f)]
    have ht := (convergence ha t f).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    have he (n : ℕ) : ∑ j ∈ range n, block α t f j =
        sample α t (2^n) f - sample α t 1 f := by
      simpa only [block, pow_zero] using sum_range_sub (fun j => sample α t (2^j) f) n
    simp_rw [he]
    exact ht.sub_const _
  rw [h.tsum_eq,add_sub_cancel]

end GaussianExpansion
end

open GaussianExpansion

theorem OMA.solution : type_of% @OMA.S_mo_109443.main := by
  intro d α t ha f
  exact ⟨fun _ hR => ⟨(sample_eq hR α t f).1,estimate ha t f hR⟩,
    convergence ha t f,absolute ha t f,series ha t f⟩

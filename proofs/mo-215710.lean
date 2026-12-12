import OMAStatements.S_mo_215710
/-!
# Simultaneous control of Pearson correlations by a cover of the population vectors

Source https://mathoverflow.net/questions/215710 by mic.

The single-pair expression in the question cannot hold as written. Even
at population correlation zero it tends to 2 exp(-T) as t decreases to
zero, whereas a continuous nondegenerate sample correlation gives limit
one. We derive the bound directly.

Within a plane the centered Gram matrix has diagonal entries A±S and
off-diagonal entry C. Put D² = S² + C². A correlation error of at least
t forces tA ≤ BD. A regular polygon detects this using only m tests of
the relative energy in two orthogonal directions. After removing the
constant observation mode the two energies in each test are independent
chi-squares with d = T-1 degrees of freedom. Exponential tilting gives
the stated factor. Independence between planes is never used.
-/

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Real
noncomputable section
namespace PearsonPlanes

/-! A two-variable version of the cosine distortion estimate of Lin and
Sinnamon, *The Generalized Wielandt Inequality in Inner Product Spaces*
(arXiv:1201.6294). We give a determinant proof and keep the singular
cases in the event. -/

lemma ratio_mono {x y e b c : ℝ} (he : 0 < e) (hb : 0 < b)
    (hc : 0 ≤ c) (hex : e^2 = x^2+c) (hby : b^2 = y^2+c) (h : x ≤ y) :
    x/e ≤ y/b := by
  rw [div_le_div_iff₀ he hb]
  have hd : (y*e)^2 - (x*b)^2 = (y-x)*(y+x)*c := by
    rw [mul_pow, mul_pow, hex, hby]
    ring
  rcases le_total 0 x with hx|hx
  · have h₁ : 0 ≤ (y-x)*(y+x)*c := by
      have : 0 ≤ y - x := sub_nonneg.mpr h
      have : 0 ≤ y := hx.trans h
      positivity
    nlinarith [mul_nonneg (hx.trans h) he.le]
  by_cases hy : y ≤ 0
  · have h₁ : (y-x)*(y+x)*c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (add_nonpos hy hx)) hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hb.le]
  exact (mul_nonpos_of_nonpos_of_nonneg hx hb.le).trans
    (mul_nonneg (le_of_not_ge hy) he.le)

lemma one_sided {x e r A D t B : ℝ} (he : 0 < e)
    (hr : r^2 ≤ 1) (hd : 0 ≤ D) (ha : D < A)
    (hdet : e^2 = x^2 + (1-r^2)*(A^2-D^2))
    (hx : x ≤ r*A+D) (ht : 0 < t) (hB : 1-r^2+t*|r| ≤ B) (h : B*D < t*A) :
    x/e - r < t := by
  have hb : 0 < A+r*D := by
    have : -1 ≤ r := by nlinarith [sq_nonneg (r+1)]
    nlinarith
  have hc : 0 ≤ (1-r^2)*(A^2-D^2) :=
    mul_nonneg (sub_nonneg.mpr hr) (by nlinarith)
  have hratio := ratio_mono he hb hc hdet (by ring) hx
  suffices (r*A+D)/(A+r*D) < t+r by linarith
  rw [div_lt_iff₀ hb]
  have hb' : 1-r^2 - t*r ≤ B := by
    linarith only [hB, mul_le_mul_of_nonneg_left (neg_le_abs r) ht.le]
  linarith only [h, mul_le_mul_of_nonneg_right hb' hd]

lemma scalar_bound {x e r A D t B : ℝ} (he : D < A → 0 < e)
    (hr : r^2 ≤ 1) (hd : 0 ≤ D) (ht : 0 < t) (htB : t ≤ B) (hB : 1-r^2+t*|r| ≤ B)
    (hdet : e^2 = x^2 + (1-r^2)*(A^2-D^2))
    (hx : (x-r*A)^2 ≤ D^2) (herr : t ≤ |x/e - r|) :
    t*A ≤ B*D := by
  by_contra! hh
  have ha : D < A := by
    apply lt_of_mul_lt_mul_left _ ht.le
    exact (mul_le_mul_of_nonneg_right htB hd).trans_lt hh
  have hb : |x/e - r| < t := by
    rw [abs_lt]
    constructor
    · have hl := one_sided (x := -x) (r := -r) (he ha) (by simpa using hr) hd ha
        (by simpa using hdet) (by nlinarith) ht (by simpa using hB) hh
      rw [neg_div] at hl
      linarith
    · exact one_sided (he ha) hr hd ha hdet (by nlinarith) ht hB hh
  exact herr.not_gt hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x y : E) := (‖x‖^2 + ‖y‖^2) / 2

def imbalance (x y : E) := (‖x‖^2 - ‖y‖^2) / 2

def spread (x y : E) := Real.sqrt (imbalance x y ^ 2 + ⟪x,y⟫_ℝ ^ 2)

lemma spread_sq (x y : E) : spread x y ^ 2 = imbalance x y ^ 2 + ⟪x,y⟫_ℝ^2 :=
  Real.sq_sqrt (by positivity)

lemma dot (x y : E) (a b c f : ℝ) :
    ⟪a • x + b • y, c • x + f • y⟫_ℝ =
      (a*c+b*f)*energy x y + ((a*c-b*f)*imbalance x y + (a*f+b*c)*⟪x,y⟫_ℝ) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y, energy, imbalance]
  ring

lemma dot_dev (x y : E) {a b c f : ℝ} (hab : a^2+b^2=1) (hcf : c^2+f^2=1) :
    (⟪a • x + b • y,c • x + f • y⟫_ℝ - (a*c+b*f)*energy x y)^2 ≤ spread x y ^ 2 := by
  rw [dot, add_sub_cancel_left, spread_sq]
  have hid : (a*c-b*f)^2+(a*f+b*c)^2=1 := by
    calc
      _ = (a^2+b^2)*(c^2+f^2) := by ring
      _ = 1 := by rw [hab,hcf,one_mul]
  nlinarith only [congrArg (fun r => r*(imbalance x y ^ 2 + ⟪x,y⟫_ℝ^2)) hid,
    sq_nonneg ((a*c-b*f)*⟪x,y⟫_ℝ - (a*f+b*c)*imbalance x y)]

lemma norm_pos (x y : E) {a b : ℝ} (hab : a^2+b^2=1)
    (h : spread x y < energy x y) : 0 < ‖a • x + b • y‖ := by
  have hd := dot_dev x y hab hab
  rw [real_inner_self_eq_norm_sq, ← sq, ← sq, hab, one_mul] at hd
  have hs : 0 ≤ spread x y := Real.sqrt_nonneg _
  by_contra! hh
  have hz := le_antisymm hh (norm_nonneg _)
  rw [hz] at hd
  nlinarith

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 600000 in
lemma spread_bound (x y : E) {a b c f t B : ℝ} (hab : a^2+b^2=1) (hcf : c^2+f^2=1)
    (ht : 0 < t) (htB : t ≤ B) (hB : 1-(a*c+b*f)^2 + t*|a*c+b*f| ≤ B)
    (herr : t ≤ |⟪a • x + b • y,c • x + f • y⟫_ℝ /
      (‖a • x + b • y‖ * ‖c • x + f • y‖) - (a*c+b*f)|) :
    t * energy x y ≤ B * spread x y := by
  have hid : (a*c+b*f)^2 + (a*f-b*c)^2 = 1 := by
    calc
      _ = (a^2+b^2)*(c^2+f^2) := by ring
      _ = 1 := by rw [hab,hcf,one_mul]
  apply scalar_bound (fun h => mul_pos (norm_pos x y hab h) (norm_pos x y hcf h))
    (by nlinarith [sq_nonneg (a*f-b*c)]) (Real.sqrt_nonneg _) ht htB hB _ (dot_dev x y hab hcf) herr
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    dot, dot, dot, spread_sq, show 1 - (a*c+b*f)^2 = (a*f-b*c)^2 by linarith]
  ring

def angle (m : ℕ) (j : Fin m) : ℝ :=
  -π + (2*(j.val:ℝ)+1)*(π/m)

lemma mesh (m : ℕ) (hm : 3 ≤ m) (a : ℝ) (ha : -π ≤ a) (hb : a ≤ π) :
    ∃ j : Fin m, |a - angle m j| ≤ π/m := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let z := (a+π)/(2*(π/m))
  have hp : 0 < 2*(π/m) := by positivity
  have hz : 0 ≤ z := div_nonneg (by linarith) hp.le
  have htop : z ≤ m := by
    rw [show z = _ from rfl, div_le_iff₀ hp]
    rw [show (m:ℝ)*(2*(π/m)) = 2*π by field_simp]
    linarith
  have hj : ∃ j : Fin m, j.val ≤ z ∧ z ≤ (j.val:ℝ)+1 := by
    by_cases he : z < m
    · exact ⟨⟨⌊z⌋₊, Nat.floor_lt hz |>.mpr he⟩, Nat.floor_le hz, (Nat.lt_floor_add_one z).le⟩
    · refine ⟨⟨m-1, by omega⟩, ?_⟩
      simp only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      constructor <;> linarith
  obtain ⟨j,hlo,hhi⟩ := hj
  have h1 := (le_div_iff₀ hp).mp hlo
  have h2 := (div_le_iff₀ hp).mp hhi
  refine ⟨j, abs_le.mpr ?_⟩
  unfold angle
  constructor <;> linarith

lemma direction (m : ℕ) (hm : 3 ≤ m) (s c : ℝ) :
    ∃ j : Fin m, Real.cos (π/m) * Real.sqrt (s^2+c^2) ≤
      Real.cos (angle m j)*s + Real.sin (angle m j)*c := by
  let z : ℂ := ⟨s,c⟩
  obtain ⟨j,hj⟩ := mesh m hm z.arg (Complex.neg_pi_lt_arg _).le (Complex.arg_le_pi _)
  have hmp : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : π/m ≤ π := div_le_self Real.pi_pos.le (by linarith)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp hj
  rw [Real.cos_abs, Real.cos_sub] at hc
  refine ⟨j, ?_⟩
  have hn : ‖z‖ = Real.sqrt (s^2+c^2) := by
    rw [Complex.norm_def]
    simp [z, Complex.normSq_apply, sq]
  rw [← hn]
  have h1 : ‖z‖ * Real.cos z.arg = s := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = c := Complex.norm_mul_sin_arg z
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg z),
    congrArg (fun x => Real.cos (angle m j)*x) h1,
    congrArg (fun x => Real.sin (angle m j)*x) h2]

def spin (φ : ℝ) (x y : E) : E × E :=
  (Real.cos (φ/2) • x + Real.sin (φ/2) • y, -Real.sin (φ/2) • x + Real.cos (φ/2) • y)

lemma spin_eq (φ : ℝ) (x y : E) :
    energy (spin φ x y).1 (spin φ x y).2 = energy x y ∧
    imbalance (spin φ x y).1 (spin φ x y).2 =
      Real.cos φ * imbalance x y + Real.sin φ * ⟪x,y⟫_ℝ := by
  have h1 := Real.cos_sq_add_sin_sq (φ/2)
  have h2 := Real.cos_two_mul (φ/2)
  have h3 := Real.sin_two_mul (φ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h2 h3
  simp only [energy, imbalance, spin, ← real_inner_self_eq_norm_sq, dot, h2, h3]
  simp only [real_inner_self_eq_norm_sq]
  constructor <;> linarith only [congrArg (fun r => r * ‖x‖^2) h1,
    congrArg (fun r => r * ‖y‖^2) h1]

lemma mesh_cos (m : ℕ) (hm : 3 ≤ m) :
    0 < Real.cos (π/m) ∧ Real.cos (π/m) < 1 := by
  have hmp : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have ht : π/m < π/2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have h0 : 0 < π/m := by positivity
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : π/m ≤ π) h0

def high (η : ℝ) (z : E × E) := η * energy z.1 z.2 ≤ imbalance z.1 z.2

lemma detect (m : ℕ) (hm : 3 ≤ m) (x y : E) {t B : ℝ} (hB : 0 < B)
    (h : t * energy x y ≤ B * spread x y) :
    ∃ j : Fin m, high (Real.cos (π/m) * t / B) (spin (angle m j) x y) := by
  obtain ⟨j,hj⟩ := direction m hm (imbalance x y) ⟪x,y⟫_ℝ
  refine ⟨j,?_⟩
  unfold high
  rw [(spin_eq _ _ _).1, (spin_eq _ _ _).2]
  apply le_trans _ hj
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change _ ≤ Real.cos (π/m) * spread x y * _
  linarith only [mul_le_mul_of_nonneg_left h (mesh_cos m hm).1.le]

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

/-! Quadratic exponential tilting. Both comparison variables have the
same number of degrees of freedom. The two tilt variances are 1±η. -/

lemma gauss_scalar {u : ℝ} (hu : 0 < u) :
    (∫ z : ℝ, Real.exp ((1-u⁻¹)/2 * z^2) ∂gaussianReal 0 1) = Real.sqrt u := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (z : ℝ) : gaussianPDFReal 0 1 z • Real.exp ((1-u⁻¹)/2 * z^2) =
      (1/Real.sqrt (2*π)) * Real.exp (-(1/(2*u)) * z^2) := by
    simp only [smul_eq_mul,gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, show π / (1/(2*u)) = 2*π*u by field_simp,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π) u]
  have hp : 0 < Real.sqrt (2*π) := by positivity
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def tilt (u : ℝ) (x : E) := Real.exp ((1-u⁻¹)/2 * ‖x‖^2)

lemma gauss_tilt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {u : ℝ} (hu : 0 < u) :
    (∫ x : E, tilt u x ∂stdGaussian E) = Real.sqrt u ^ Module.finrank ℝ E := by
  let L := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hn (g : Fin L → ℝ) : ‖∑ i, g i • b i‖ ^ 2 = ∑ i, g i ^ 2 := by
    rw [← b.equiv_apply_euclideanSpace (WithLp.toLp 2 g), LinearIsometryEquiv.norm_map,
      EuclideanSpace.real_norm_sq_eq]
  unfold tilt
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Finset.measurable_sum _ (by fun_prop)).aemeasurable (by fun_prop)]
  change (∫ g : Fin L → ℝ, Real.exp ((1-u⁻¹)/2 * ‖∑ i, g i • b i‖ ^ 2) ∂Measure.pi fun _ => gaussianReal 0 1) = _
  simp_rw [hn, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun z : ℝ => Real.exp ((1-u⁻¹)/2 * z^2)),
    gauss_scalar hu, Fintype.card_fin]

lemma high_prob {η : ℝ} (hp : 0 < η) (hl : η < 1) :
    ((stdGaussian E).prod (stdGaussian E)).real {z | high η z} ≤
      Real.sqrt (1-η^2)^Module.finrank ℝ E := by
  let μ := (stdGaussian E).prod (stdGaussian E)
  let f : E × E → ℝ := fun z => tilt (1+η) z.1 * tilt (1-η) z.2
  have ha : 0 < 1+η := by linarith
  have hb : 0 < 1-η := by linarith
  have hc : 0 < 1-η^2 := by nlinarith
  have he : (∫ z, f z ∂μ) = Real.sqrt (1-η^2)^Module.finrank ℝ E := by
    unfold f μ
    rw [integral_prod_mul, gauss_tilt E ha, gauss_tilt E hb,
      ← mul_pow, ← Real.sqrt_mul ha.le, show (1+η)*(1-η) = 1-η^2 by ring]
  have hi : Integrable f μ := by
    by_contra h
    rw [integral_undef h] at he
    exact (by positivity : 0 < Real.sqrt (1-η^2)^Module.finrank ℝ E).ne he
  have hpos : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun z =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hsub : {z : E × E | high η z} ⊆ {z | 1 ≤ f z} := by
    intro z hz
    change 1 ≤ f z
    unfold f tilt
    rw [← Real.exp_add, Real.one_le_exp_iff]
    unfold high energy imbalance at hz
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hz hp.le]
  have hmark := mul_meas_ge_le_integral_of_nonneg hpos hi 1
  rw [one_mul, he] at hmark
  exact (measureReal_mono hsub).trans hmark

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

variable {L d : ℕ}

lemma combo_inner (u w : V L) (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0)
    (a b c f : ℝ) :
    ⟪a • u + b • w, c • u + f • w⟫_ℝ = a*c+b*f := by
  rw [dot]
  simp [energy, imbalance, hu, hw, ho]

lemma combo_norm (u w : V L) (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0)
    (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq, combo_inner u w hu hw ho, sq, sq]

lemma combo_column (u w : V L) (a b : ℝ) (g : Fin L → V (d+1)) :
    column (a • u + b • w) g = a • column u g + b • column w g := by
  simp [column, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

lemma sum_norm (u w : V L) (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0)
    (x y : V (d+1)) :
    ∑ l, ‖u l • x + w l • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have hf (l : Fin L) : ‖u l • x + w l • y‖^2 =
      u l^2 * ‖x‖^2 + w l^2 * ‖y‖^2 + u l*w l*(2*⟪x,y⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, dot]
    unfold energy imbalance
    ring
  have hs : ∑ l, u l*w l = 0 := by
    simpa [PiLp.inner_apply, Real.inner_apply, mul_comm] using ho
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hu, hw, hs]
  ring

def obs (d : ℕ) (u w : V L) (g : Fin L → V (d+1)) : contrasts d × contrasts d :=
  ((contrasts d).orthogonalProjectionOnto (column u g),
   (contrasts d).orthogonalProjectionOnto (column w g))

lemma obs_law (d : ℕ) (u w : V L) (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0) :
    HasLaw (obs d u w) ((stdGaussian (contrasts d)).prod (stdGaussian (contrasts d)))
      (Measure.pi fun _ : Fin L => stdGaussian (V (d+1))) := by
  have hm : Measurable (obs d u w) := by unfold obs column; fun_prop
  refine ⟨hm.aemeasurable, charFun_eq_prod_iff.mp fun t => ?_⟩
  let x := t.ofLp.1
  let y := t.ofLp.2
  let z (l : Fin L) : V (d+1) := u l • (x : V (d+1)) + w l • (y : V (d+1))
  have hh (g : Fin L → V (d+1)) :
      ⟪WithLp.toLp 2 (obs d u w g), t⟫_ℝ = ∑ l, ⟪g l,z l⟫_ℝ := by
    simp only [WithLp.prod_inner_apply, obs, z, x, y,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, column, sum_inner,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, Finset.sum_add_distrib]
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), integral_map hm.aemeasurable
    (by fun_prop)]
  simp_rw [hh, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    integral_fintype_prod_eq_prod (f := fun l q => Complex.exp (⟪q,z l⟫_ℝ * Complex.I)),
    ← charFun_apply, charFun_stdGaussian, ← Complex.exp_sum]
  have hz : ∑ l, ‖z l‖^2 = ‖x‖^2+‖y‖^2 :=
    sum_norm u w hu hw ho (x : V (d+1)) (y : V (d+1))
  rw [← Complex.exp_add, ← Finset.sum_div, Finset.sum_neg_distrib]
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, hz, Complex.ofReal_add]
  congr 1
  dsimp [x,y]
  ring

lemma dim_contrasts (d : ℕ) : Module.finrank ℝ (contrasts d) = d := by
  have : Fact (Module.finrank ℝ (V (d+1)) = d+1) := ⟨by simp [V]⟩
  apply Submodule.finrank_orthogonal_span_singleton
  intro h
  have he := congrArg (fun z : V (d+1) => z 0) h
  simp at he

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

variable {L N K : ℕ}

lemma spin_law (d : ℕ) (u w : V L) (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0) (φ : ℝ) :
    HasLaw (fun g => spin φ (obs d u w g).1 (obs d u w g).2)
      ((stdGaussian (contrasts d)).prod (stdGaussian (contrasts d)))
      (Measure.pi fun _ : Fin L => stdGaussian (V (d+1))) := by
  have h := Real.cos_sq_add_sin_sq (φ/2)
  have hu' : ‖(spin φ u w).1‖ = 1 := by
    have hs : ‖(spin φ u w).1‖^2 = 1 := (combo_norm _ _ hu hw ho _ _).trans h
    nlinarith [norm_nonneg (spin φ u w).1]
  have hw' : ‖(spin φ u w).2‖ = 1 := by
    have hs : ‖(spin φ u w).2‖^2 = 1 := (combo_norm _ _ hu hw ho (-Real.sin (φ/2))
      (Real.cos (φ/2))).trans (by nlinarith)
    nlinarith [norm_nonneg (spin φ u w).2]
  have ho' : ⟪(spin φ u w).1, (spin φ u w).2⟫_ℝ = 0 := by
    simp only [spin, combo_inner _ _ hu hw ho]
    ring
  apply (obs_law d _ _ hu' hw' ho').congr
  filter_upwards with g
  simp only [obs, spin, combo_column, map_add, map_smul]

def alarm (d : ℕ) (u w : V L) (φ η : ℝ) : Set (Fin L → V (d+1)) :=
  {g | high η (spin φ (obs d u w g).1 (obs d u w g).2)}

lemma alarm_prob (d m : ℕ) (hm : 3 ≤ m) (u w : V L)
    (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0)
    (j : Fin m) {t B : ℝ} (ht : 0 < t) (htB : t ≤ B) :
    (Measure.pi fun _ : Fin L => stdGaussian (V (d+1))).real
      (alarm d u w (angle m j) (Real.cos (π/m)*t/B)) ≤
      Real.sqrt (1 - (Real.cos (π/m)*t/B)^2)^d := by
  obtain ⟨h0,h1⟩ := mesh_cos m hm
  have hB := ht.trans_le htB
  have hp : 0 < Real.cos (π/m)*t/B := by positivity
  have hl : Real.cos (π/m)*t/B < 1 := by
    rw [div_lt_iff₀ hB]
    nlinarith
  have hr := high_prob (E := contrasts d) hp hl
  rw [dim_contrasts] at hr
  have hM : MeasurableSet {z : contrasts d × contrasts d | high (Real.cos (π/m)*t/B) z} := by
    unfold high imbalance energy
    exact measurableSet_le (by fun_prop) (by fun_prop)
  exact (spin_law d u w hu hw ho (angle m j)).measureReal_eq hM |>.trans_le hr

lemma alarm_for_pair (d m : ℕ) (hm : 3 ≤ m) (u w : V L)
    (hu : ‖u‖=1) (hw : ‖w‖=1) (ho : ⟪u,w⟫_ℝ = 0)
    (a b c f : ℝ) (ha : ‖a • u + b • w‖ = 1) (hc : ‖c • u + f • w‖ = 1)
    {t B : ℝ} (ht : 0 < t) (htB : t ≤ B)
    (hB : 1-⟪a • u + b • w,c • u + f • w⟫_ℝ^2 + t*|⟪a • u + b • w,c • u + f • w⟫_ℝ| ≤ B)
    (g : Fin L → V (d+1))
    (herr : t ≤ |pearson (column (a • u + b • w) g) (column (c • u + f • w) g) -
      ⟪a • u + b • w,c • u + f • w⟫_ℝ|) :
    ∃ j : Fin m, g ∈ alarm d u w (angle m j) (Real.cos (π/m)*t/B) := by
  have hab : a^2+b^2=1 := by rw [← combo_norm _ _ hu hw ho, ha, one_pow]
  have hcf : c^2+f^2=1 := by rw [← combo_norm _ _ hu hw ho, hc, one_pow]
  rw [combo_inner _ _ hu hw ho] at hB herr
  simp only [pearson, combo_column, map_add, map_smul] at herr
  exact detect m hm (obs d u w g).1 (obs d u w g).2 (ht.trans_le htB)
    (spread_bound _ _ hab hcf ht htB hB herr)

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

variable {L N K : ℕ} {v : Fin N → V L} {u w : Fin K → V L}

lemma weighted (hv : ∀ i, ‖v i‖ = 1) (hcov : Covers v u w)
    (d m : ℕ) (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t)
    (B : Fin K → ℝ) (hb : Admissible v u w t B) :
    tail v d t ≤ ∑ p, (m : ℝ) * (Real.sqrt (1 - (Real.cos (π/m)*t/B p)^2))^d := by
  let A := fun (p : Fin K) (j : Fin m) => alarm d (u p) (w p) (angle m j) (Real.cos (π/m)*t/B p)
  let μ := Measure.pi fun _ : Fin L => stdGaussian (V (d+1))
  calc
    tail v d t ≤ μ.real (⋃ p, ⋃ j, A p j) := by
      refine measureReal_mono ?_
      rintro g ⟨i,k,he⟩
      obtain ⟨p,a,b,c,f,h₁,h₂,h₃⟩ := hb.2 i k
      obtain ⟨h₄,h₅,h₆⟩ := hcov.1 p
      have hi := hv i
      have hk := hv k
      rw [h₁] at hi
      rw [h₂] at hk
      rw [h₁,h₂] at he h₃
      obtain ⟨j,hj⟩ := alarm_for_pair d m hm _ _ h₄ h₅ h₆ a b c f hi hk ht (hb.1 p) h₃ g he
      exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨j,hj⟩⟩
    _ ≤ ∑ p, μ.real (⋃ j, A p j) := measureReal_iUnion_fintype_le _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      apply (measureReal_iUnion_fintype_le (A p)).trans
      obtain ⟨h₄,h₅,h₆⟩ := hcov.1 p
      have hp := Finset.sum_le_sum (s := Finset.univ)
        (fun (j : Fin m) _ => alarm_prob d m hm _ _ h₄ h₅ h₆ j ht (hb.1 p))
      simpa [A, μ] using hp

lemma pearson_le (d : ℕ) (x y : V (d+1)) : |pearson x y| ≤ 1 :=
  abs_real_inner_div_norm_mul_norm_le_one _ _

lemma uniform (hv : ∀ i, ‖v i‖ = 1) (hcov : Covers v u w)
    (d m : ℕ) (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    let η := Real.cos (π / m) * t / (1 + t^2 / 4)
    tail v d t ≤ if t ≤ 2 then min 1 ((K : ℝ) * m * (Real.sqrt (1 - η^2))^d) else 0 := by
  split_ifs with ht'
  · have ha : Admissible v u w t (fun _ => 1+t^2/4) := by
      refine ⟨fun _ => ?_, ?_⟩
      · nlinarith [sq_nonneg (t-2)]
      intro i j
      obtain ⟨p,a,b,c,f,h1,h2⟩ := hcov.2 i j
      refine ⟨p,a,b,c,f,h1,h2,?_⟩
      nlinarith only [sq_nonneg (|⟪v i,v j⟫_ℝ| - t/2), sq_abs ⟪v i,v j⟫_ℝ]
    apply le_min measureReal_le_one
    simpa [mul_assoc, tail] using weighted hv hcov d m hm ht _ ha
  · have he : {g : Fin L → V (d+1) | ∃ i j, t ≤
        |pearson (column (v i) g) (column (v j) g) - ⟪v i,v j⟫_ℝ|} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro g ⟨i,j,hg⟩
      apply ht'
      have hi := abs_real_inner_le_norm (v i) (v j)
      rw [hv,hv] at hi
      apply (hg.trans (abs_sub _ _)).trans
      linarith [pearson_le d (column (v i) g) (column (v j) g)]
    simp [tail,he]

end PearsonPlanes
end

noncomputable section
namespace PearsonPlanes

variable {L N : ℕ}

lemma extend_pair (hL : 2 ≤ L) (x y : V L) (hx : ‖x‖ = 1) :
    ∃ w : V L, ‖w‖=1 ∧ ⟪x,w⟫_ℝ=0 ∧ ∃ a b : ℝ, y = a • x + b • w := by
  let r := ⟪x,y⟫_ℝ
  let z := y - r • x
  have hr : ⟪x,z⟫_ℝ = 0 := by
    simp [z,r,inner_sub_right,real_inner_smul_right,hx]
  obtain ⟨q,hq,ho,hz⟩ : ∃ q : V L, q ≠ 0 ∧ ⟪x,q⟫_ℝ = 0 ∧ ∃ s : ℝ, z = s • q := by
    by_cases h : z = 0
    · have hx0 := norm_ne_zero_iff.mp (hx ▸ (by norm_num) : ‖x‖ ≠ 0)
      have : Fact (Module.finrank ℝ (V L) = (L-1)+1) := ⟨by simp [V]; omega⟩
      have hrank := Submodule.finrank_orthogonal_span_singleton (n := L-1) (𝕜 := ℝ) hx0
      have : Nontrivial (↥(ℝ ∙ x)ᗮ) := Module.finrank_pos_iff.mp (by rw [hrank]; omega)
      obtain ⟨q,hq⟩ := exists_ne (0 : ↥(ℝ ∙ x)ᗮ)
      exact ⟨q,fun he => hq (Subtype.ext he),
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.prop,0,by simpa using h⟩
    exact ⟨z,h,hr,1,by simp⟩
  obtain ⟨s,hs⟩ := hz
  refine ⟨‖q‖⁻¹ • q, ?_, by simp [real_inner_smul_right, ho], r, s * ‖q‖, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hq]
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), mul_one, ← hs]
    exact (add_sub_cancel _ _).symm

lemma covers_exist (v : Fin N → V L) (hv : ∀ i, ‖v i‖ = 1) (hL : 2 ≤ L) :
    ∃ K ≤ max 1 (N.choose 2), ∃ u w : Fin K → V L, Covers v u w := by
  rcases lt_or_ge N 2 with hN|hN
  · interval_cases N
    · exact ⟨0, by omega, v, v, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨w,hw,ho,_⟩ := extend_pair hL _ (v 0) (hv 0)
    refine ⟨1, le_max_left _ _,v,fun _ => w,?_,?_⟩
    · intro p
      rw [Subsingleton.elim p 0]
      exact ⟨hv _,hw,ho⟩
    intro i j
    exact ⟨0,1,0,1,0,by simp [Subsingleton.elim i (0 : Fin 1)],
      by simp [Subsingleton.elim j (0 : Fin 1)]⟩
  let S := Finset.powersetCard 2 (Finset.univ : Finset (Fin N))
  have hplanes (s : ↥S) :
      ∃ u w : V L, (‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u,w⟫_ℝ = 0) ∧
        ∀ i ∈ s.val, ∃ a b : ℝ, v i = a • u + b • w := by
    obtain ⟨i,j,_,hij⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.prop).2
    obtain ⟨w,hw,ho,hj⟩ := extend_pair hL _ (v j) (hv i)
    refine ⟨v i,w,⟨hv i,hw,ho⟩,?_⟩
    rw [hij]
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨1,0,by simp⟩
    exact hj
  choose u w h using hplanes
  refine ⟨S.card, ?_,u ∘ S.equivFin.symm,w ∘ S.equivFin.symm,
    fun p => (h (S.equivFin.symm p)).1,?_⟩
  · simp [S,Finset.card_powersetCard]
  intro i j
  obtain ⟨s,hs,hu,hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({i,j} : Finset (Fin N))) (n := 2)
    Finset.card_le_two
    (by simpa using hN)
  let p : ↥S := ⟨s,Finset.mem_powersetCard.mpr ⟨hu,hc⟩⟩
  obtain ⟨a,b,ha⟩ := (h p).2 i (hs (by simp))
  obtain ⟨c,f,hc'⟩ := (h p).2 j (hs (by simp))
  exact ⟨S.equivFin p,a,b,c,f,by simpa using ha,by simpa using hc'⟩
end PearsonPlanes
end

open PearsonPlanes

theorem OMA.solution : type_of% @OMA.S_mo_215710.main := by
  intro N L v hv
  refine ⟨covers_exist v hv,?_⟩
  intro K d m u w _ hm h t ht
  exact ⟨uniform hv h d m hm ht, weighted hv h d m hm ht⟩

import OMAStatements.S_mo_280106
/-!
# A gamma formula with an exact finiteness criterion for normal–Wishart moments

Source https://mathoverflow.net/questions/280106 by ejlouw.

Start with Bartlett coordinates as specified in the statement. To handle
cancellations, first prove a general result on weighted polynomial
integrals, allowing the shifted shapes themselves to be nonpositive.
Coordinate contractions separate the monomials of a polynomial. Apply
this to the numerator obtained by clearing the determinant in the mean.
Finally test the last diagonal hyperplane to obtain the simpler criterion
for a single raw product in dimension at least two.
-/

open OMA.S_mo_280106 MeasureTheory MvPolynomial Matrix
open scoped Matrix
noncomputable section
namespace JointMoments

lemma kernel_nonneg (δ : Bool) (b x : ℝ) : 0 ≤ kernel δ b x := by
  unfold kernel
  split
  · exact le_rfl
  positivity

lemma kernel_meas (δ : Bool) (b : ℝ) : Measurable (kernel δ b) := by
  unfold kernel
  apply Measurable.ite
  · exact (measurableSet_singleton (0 : ℝ)).union
      ((MeasurableSet.const _).inter measurableSet_Iio)
  · exact measurable_const
  · fun_prop

def front (b : ℝ) (k : ℕ) (x : ℝ) :=
  x ^ (b+k-1) * Real.exp (-(1/2) * x^2)

lemma positive_axis (δ : Bool) (b x : ℝ) (k : ℕ) (hx : 0 < x) :
    x^k * kernel δ b x = front b k x := by
  simp only [kernel, hx.ne', hx.not_gt, and_false, or_self, if_false, abs_of_pos hx, front]
  rw [show b+(k:ℝ)-1 = b-1+k by ring, Real.rpow_add_natCast hx.ne']
  ring

def half (b : ℝ) (k : ℕ) : ℝ → ℝ :=
  (Set.Ioi (0:ℝ)).indicator (front b k)

lemma decompose (δ : Bool) (b : ℝ) (k : ℕ) :
    (fun x => x^k * kernel δ b x) =
      (fun x => half b k x + (if δ then 0 else (-1:ℝ)^k) * half b k (-1*x)) := by
  funext x
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [positive_axis δ _ _ _ hx]
    simp [half,hx, show ¬0 < -x by linarith]
  · subst x
    simp [kernel, half]
  · have hnx : 0 < -x := by linarith
    have he := positive_axis false b (-x) k hnx
    cases δ
    · have hn : kernel false b (-x) = kernel false b x := by simp [kernel]
      rw [hn,neg_pow] at he
      simp only [half, neg_one_mul, Set.indicator_of_notMem
        (show x ∉ Set.Ioi 0 from hx.not_gt), Set.indicator_of_mem
        (show -x ∈ Set.Ioi 0 from hnx), Bool.false_eq_true, if_false, zero_add]
      rw [← he,← mul_assoc, ← mul_assoc, ← mul_pow]
      norm_num
    · simp [half, kernel, hx, hx.not_gt]

lemma axis_formula (δ : Bool) (b : ℝ) (k : ℕ) (hb : 0 < b+k) :
    Integrable (fun x => x^k * kernel δ b x) ∧
    (∫ x, x^k * kernel δ b x) = factor δ b k := by
  have hq : -1 < b+k-1 := by linarith
  have hh : Integrable (half b k) := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) hq)
  have hm := hh.comp_mul_left' (by norm_num : (-1:ℝ) ≠ 0)
  have hr := hm.const_mul (if δ then 0 else (-1:ℝ)^k)
  rw [decompose]
  refine ⟨hh.add hr, ?_⟩
  have he : (∫ x, half b k x) =
      (1/2:ℝ)^(-(b+k)/2) * (1/2) * Real.Gamma ((b+k)/2) := by
    unfold half front
    rw [integral_indicator measurableSet_Ioi]
    have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
      hq (by norm_num : (0:ℝ) < 1/2)
    rw [sub_add_cancel] at h
    simpa using h
  rw [integral_add hh hr, integral_const_mul, Measure.integral_comp_mul_left, he]
  cases δ <;> simp [factor]
  ring

lemma axis_necessary (δ : Bool) (b : ℝ) (k : ℕ)
    (h : Integrable (fun x => |x^k * kernel δ b x|)) : 0 < b+k := by
  have hh : IntegrableOn (fun x : ℝ => x^(b+k-1)) (Set.Ioo 0 1) := by
    have hi := (h.const_mul (Real.exp 1)).integrableOn (s := Set.Ioo 0 1)
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hx₁,hx₂⟩ := hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx₁ _),
      positive_axis δ b x k hx₁]
    unfold front
    rw [abs_of_pos (by positivity : 0 < x^(b+k-1)*Real.exp (-(1/2)*x^2)),
      mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by nlinarith))
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hh
  linarith

end JointMoments
end

noncomputable section
namespace JointMoments

variable {I : Type} [Fintype I] (δ : I → Bool) (b : I → ℝ)

def wt (x : I → ℝ) : ℝ := ∏ i, kernel (δ i) (b i) (x i)

lemma wt_nonneg (x : I → ℝ) : 0 ≤ wt δ b x := Finset.prod_nonneg
  fun _ _ => kernel_nonneg _ _ _

lemma wt_meas : Measurable (wt δ b) := by
  exact Finset.measurable_prod _ fun i _ =>
    (kernel_meas (δ i) (b i)).comp (measurable_pi_apply i)

def term (e : I →₀ ℕ) (x : I → ℝ) : ℝ :=
  (∏ i, (x i)^(e i)) * wt δ b x

lemma term_meas (e : I →₀ ℕ) : Measurable (term δ b e) :=
  (Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply i).pow_const (e i)).mul (wt_meas δ b)

lemma term_eq (e : I →₀ ℕ) :
    term δ b e = fun x => ∏ i, ((x i)^(e i) * kernel (δ i) (b i) (x i)) := by
  ext x
  rw [term,wt,Finset.prod_mul_distrib]

lemma term_value (e : I →₀ ℕ) (h : ∀ i, 0 < b i + e i) :
    Integrable (term δ b e) ∧
    (∫ x, term δ b e x) = ∏ i, factor (δ i) (b i) (e i) := by
  rw [term_eq]
  have hi := fun i => (axis_formula (δ i) (b i) (e i) (h i)).1
  refine ⟨Integrable.fintype_prod (f := fun i x => x^(e i)*kernel (δ i) (b i) x) hi, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (fun i x => x^(e i)*kernel (δ i) (b i) x)]
  exact Finset.prod_congr rfl fun i _ => (axis_formula _ _ _ (h i)).2

lemma term_necessary (e : I →₀ ℕ) (h : Integrable (term δ b e)) :
    ∀ i, 0 < b i + e i := by
  have hp : 0 < ∫ x, |term δ b e x| := by
    apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _) h.abs).mpr
    let U : Set (I → ℝ) := ⋂ i, {x | 0 < x i}
    have hu : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
    have hn : U.Nonempty := ⟨fun _ => 1,Set.mem_iInter.mpr fun _ => (zero_lt_one : (0:ℝ) < 1)⟩
    apply (hu.measure_pos volume hn).trans_le
    apply measure_mono
    intro x hx
    rw [Function.mem_support, term_eq, abs_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hxi : 0 < x i := Set.mem_iInter.mp hx i
    rw [positive_axis _ _ _ _ hxi,front]
    positivity
  rw [term_eq] at hp
  simp_rw [Finset.abs_prod] at hp
  rw [integral_fintype_prod_volume_eq_prod (fun i x => |x^(e i)*kernel (δ i) (b i) x|)] at hp
  intro i
  apply axis_necessary (δ i)
  by_contra hi
  exact Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ i) (integral_undef hi)

lemma mass (h : ∀ i, 0 < b i) :
    (∫ x, wt δ b x) = ∏ i, factor (δ i) (b i) 0 := by
  simpa [term] using (term_value δ b 0 (by simpa using h)).2

end JointMoments
end

noncomputable section
namespace JointMoments

/-! Dilating a coordinate towards zero preserves integrability even for
shifted shapes which do not give a finite base measure. The exponential
decay is only weaker after contraction. -/

lemma kernel_scale (δ : Bool) (b x r : ℝ) (hr : 0 < r) (hl : r ≤ 1) :
    r^(b-1) * kernel δ b x ≤ kernel δ b (r*x) := by
  have he : r*x < 0 ↔ x < 0 := by constructor <;> intro h <;> nlinarith
  simp only [kernel, mul_eq_zero, hr.ne', false_or, he]
  split
  · simp
  rw [abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg x),← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (show r^2 ≤ 1 by nlinarith) (sq_nonneg x)]

variable {I : Type} [Fintype I] (δ : I → Bool) (b : I → ℝ)

lemma linear_scale (r : I → ℝ) (hr : ∀ i, 0 < r i) {g : (I → ℝ) → ℝ}
    (hg : Integrable g) : Integrable (fun x : I → ℝ => g (fun i => r i * x i)) := by
  let L : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i => r i * x i
      invFun := fun x i => (r i)⁻¹ * x i
      left_inv := fun x => funext fun i => inv_mul_cancel_left₀ (hr i).ne' _
      right_inv := fun x => funext fun i => mul_inv_cancel_left₀ (hr i).ne' _
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun a x => funext fun i => mul_left_comm _ _ _ }
  have he := Real.map_linearMap_volume_pi_eq_smul_volume_pi L.isUnit_det'.ne_zero
  have hi : Integrable g (Measure.map L.toLinearMap volume) := by
    rw [he]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact hi.comp_measurable L.toLinearMap.continuous_of_finiteDimensional.measurable

lemma weighted_scale (r : I → ℝ) (hr : ∀ i, 0 < r i) (hl : ∀ i, r i ≤ 1)
    {f : (I → ℝ) → ℝ} (hm : Measurable f) (hf : Integrable (fun x => f x * wt δ b x)) :
    Integrable (fun x : I → ℝ => f (fun i => r i * x i) * wt δ b x) := by
  let c := ∏ i, (r i)^(b i-1)
  have hc : 0 < c := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr i) _
  rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]
  apply (linear_scale r hr hf).mono
  · exact (measurable_const.mul ((hm.comp (by fun_prop)).mul (wt_meas δ b))).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc, abs_mul, abs_of_nonneg (wt_nonneg _ _ _),
    mul_left_comm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold c wt
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (Real.rpow_nonneg (hr i).le _)
    (kernel_nonneg _ _ _)) (fun i _ => kernel_scale _ _ _ _ (hr i) (hl i))

def mix (s : Finset (I →₀ ℕ)) (a : (I →₀ ℕ) → ℝ) (x : I → ℝ) :=
  ∑ e ∈ s, a e * term δ b e x

def mon (x : I → ℝ) (e : I →₀ ℕ) := ∏ i, (x i)^(e i)

lemma scale_mix (r : I → ℝ) (hr : ∀ i, 0 < r i) (hl : ∀ i, r i ≤ 1)
    (s : Finset (I →₀ ℕ)) (a : (I →₀ ℕ) → ℝ) (hf : Integrable (mix δ b s a)) :
    Integrable (mix δ b s (fun e => mon r e * a e)) := by
  let F := fun x : I → ℝ => ∑ e ∈ s, a e * mon x e
  have hm : Measurable F := by unfold F mon; fun_prop
  have hh : Integrable (fun x => F x * wt δ b x) := by
    change Integrable (fun x => ∑ e ∈ s, a e * term δ b e x) at hf
    simpa only [F,Finset.sum_mul,mul_assoc,mon,term] using hf
  have hi := weighted_scale δ b r hr hl hm hh
  apply hi.congr
  filter_upwards with x
  simp only [F,Finset.sum_mul,mon,mix,term,mul_pow,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

end JointMoments
end

noncomputable section
namespace JointMoments

variable {I : Type} [Fintype I] (δ : I → Bool) (b : I → ℝ)

/-- Eliminate one other exponent at each step. A coordinate contraction is
diagonal on the monomials and can distinguish any two different ones. -/
lemma isolate (e : I →₀ ℕ) (s : Finset (I →₀ ℕ)) (a : (I →₀ ℕ) → ℝ)
    (he : e ∈ s) (ha : a e ≠ 0) (hf : Integrable (mix δ b s a)) :
    Integrable (term δ b e) := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hh : ∃ j ∈ s, e ≠ j
    · obtain ⟨j,hj,hej⟩ := hh
      obtain ⟨i,hi⟩ : ∃ i, e i ≠ j i := by
        by_contra! ht
        exact hej (Finsupp.ext ht)
      let r := fun k => if k = i then (1/2:ℝ) else 1
      have hr : ∀ k, 0 < r k := by intro k; unfold r; split <;> norm_num
      have hl : ∀ k, r k ≤ 1 := by intro k; unfold r; split <;> norm_num
      have hm (f : I →₀ ℕ) : mon r f = (1/2:ℝ)^(f i) := by
        unfold mon
        rw [Finset.prod_eq_single i]
        · simp [r]
        · intro k _ hk
          simp [r,hk]
        · simp
      have hn : mon r e ≠ mon r j := by
        rw [hm,hm]
        exact fun h => hi (pow_right_injective₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) h)
      let c := fun f => (mon r f - mon r j) * a f
      refine ih (s.erase j) (Finset.erase_ssubset hj) c (Finset.mem_erase.mpr ⟨hej,he⟩)
        (mul_ne_zero (sub_ne_zero.mpr hn) ha) ?_
      have hi' := (scale_mix δ b r hr hl s a hf).sub (hf.const_mul (mon r j))
      apply hi'.congr
      filter_upwards with x
      simp only [Pi.sub_apply, mix, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase s _ hj]
      simp only [mul_assoc, sub_self, zero_add]
      exact Finset.sum_congr rfl fun f _ => by unfold c; ring
    · have hs : s = {e} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => by_contra fun hn => hh ⟨j,hj,Ne.symm hn⟩, by rintro rfl; exact he⟩
      rw [hs] at hf
      rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ha)]
      rw [show mix δ b {e} a = fun x => a e * term δ b e x by ext x; simp [mix]] at hf
      exact hf

lemma evaluate (P : MvPolynomial I ℝ) :
    let g := fun x => eval x P * wt δ b x
    (Integrable g ↔ ∀ e ∈ P.support, ∀ i, 0 < b i + e i) ∧
    (Integrable g → (∫ x, g x) = ∑ e ∈ P.support,
      coeff e P * ∏ i, factor (δ i) (b i) (e i)) := by
  have he : (fun x => eval x P * wt δ b x) = mix δ b P.support (fun e => coeff e P) := by
    funext x
    simp only [eval_eq',Finset.sum_mul,mix,term,mul_assoc]
  have hm : Integrable (mix δ b P.support (fun e => coeff e P)) ↔
      ∀ e ∈ P.support, ∀ i, 0 < b i + e i := by
    constructor
    · intro h e he
      exact term_necessary δ b e (isolate δ b e _ _ he (mem_support_iff.mp he) h)
    intro h
    exact integrable_finsetSum _ fun e he => ((term_value δ b e (h e he)).1).const_mul _
  dsimp only
  rw [he]
  refine ⟨hm, fun h => ?_⟩
  unfold mix
  rw [integral_finsetSum _ (fun e he => ((term_value δ b e (hm.mp h e he)).1).const_mul _)]
  exact Finset.sum_congr rfl fun e he => by rw [integral_const_mul,(term_value δ b e (hm.mp h e he)).2]

end JointMoments
end

noncomputable section
namespace JointMoments

variable {d : ℕ}

def diagProd (x : Idx d → ℝ) := ∏ i : Fin d, x (.inr (i,i))

lemma det_lower (x : Idx d → ℝ) : (lower x).det = diagProd x := by
  have h : (lower x).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [lower,not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [lower, diagProd]

lemma eval_D (x : Idx d → ℝ) : eval x (D d) = diagProd x := by
  simp [D,diagProd]

lemma eval_symbolic (x : Idx d → ℝ) (S : Mat d) :
    (symbolic S).map (eval x) = S * lower x := by
  unfold symbolic
  rw [Matrix.map_mul]
  congr 1
  · ext i j
    simp
  · ext i j
    simp [lower,apply_ite (eval x)]

lemma eval_precision (x : Idx d → ℝ) (S : Mat d) (i j : Fin d) :
    eval x ((symbolic S * (symbolic S)ᵀ) i j) = precision S x i j := by
  change ((symbolic S * (symbolic S)ᵀ).map (eval x)) i j = _
  rw [Matrix.map_mul]
  change ((symbolic S).map (eval x) * ((symbolic S).map (eval x))ᵀ) i j = _
  rw [eval_symbolic]
  rfl

lemma eval_adj (x : Idx d → ℝ) (S : Mat d) (i : Fin d) :
    eval x (((symbolic S).adjugateᵀ *ᵥ fun j => X (.inl j)) i) =
      ((S * lower x).adjugateᵀ *ᵥ fun j => x (.inl j)) i := by
  rw [RingHom.map_mulVec]
  have he : (symbolic S).adjugate.map (eval x) = (S * lower x).adjugate := by
    rw [← eval_symbolic x S]
    exact (eval x).map_adjugate (symbolic S)
  change (((symbolic S).adjugate.map (eval x))ᵀ *ᵥ fun j => eval x (X (.inl j))) i = _
  simp only [he,eval_X]

lemma eval_num (x : Idx d → ℝ) (hx : diagProd x ≠ 0) (m : Fin d → ℝ) (lam : ℝ) (S : Mat d)
    (e : Expr d) : eval x (e.numerator m lam S) =
      e.value (mean m lam S x) (precision S x) * diagProd x ^ e.degree := by
  induction e with
  | const c => simp [Expr.numerator,Expr.degree,Expr.value]
  | prec i j => simp only [Expr.numerator,Expr.degree,Expr.value,pow_zero,mul_one,eval_precision]
  | mu i =>
    simp only [Expr.numerator,Expr.degree,Expr.value, map_add,map_mul,eval_C,eval_D,eval_adj,
      mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.det_mul, det_lower, transpose_smul, smul_mulVec,pow_one,_root_.mul_inv_rev]
    field_simp
  | add e f he hf =>
    simp only [Expr.numerator,Expr.degree,Expr.value, map_add,map_mul,map_pow,eval_D,he,hf]
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (le_max_left e.degree f.degree),
      mul_assoc _ (diagProd x ^ f.degree),← pow_add,
      Nat.add_sub_of_le (le_max_right e.degree f.degree), add_mul]
  | mul e f he hf =>
    simp only [Expr.numerator,Expr.degree,Expr.value,map_mul,he,hf,pow_add]
    ring

end JointMoments
end

noncomputable section
namespace JointMoments

variable {d : ℕ}

lemma kernel_shift (b x : ℝ) (q : ℕ) :
    kernel true b x = x^q * kernel true (b-q) x := by
  by_cases hx : 0 < x
  · rw [positive_axis _ _ _ _ hx]
    simp only [kernel,hx.ne',hx.not_gt,and_false,or_self,if_false,front,abs_of_pos hx]
    rw [sub_add_cancel]
  have hh : x = 0 ∨ (true = true ∧ x < 0) := by
    rcases (le_of_not_gt hx).eq_or_lt with he|he
    · exact Or.inl he
    exact Or.inr ⟨rfl,he⟩
  rw [kernel,kernel,if_pos hh,if_pos hh,mul_zero]

lemma diag_eq (x : Idx d → ℝ) :
    diagProd x = ∏ i, if diagOnly i then x i else 1 := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [diagOnly,diagProd]

lemma wt_shift (x : Idx d → ℝ) (ν : ℝ) (q : ℕ) :
    wt diagOnly (shape ν 0) x = diagProd x ^ q * wt diagOnly (shape ν q) x := by
  rw [diag_eq, ← Finset.prod_pow]
  unfold wt
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro (i|⟨i,j⟩) _
  · simp [shape,diagOnly]
  by_cases h : i = j
  · subst j
    simpa [shape,diagOnly] using kernel_shift (ν-i.val) (x (.inr (i,i))) q
  simp [shape,diagOnly,h]

lemma shape_pos (ν : ℝ) (hv : (d:ℝ)-1 < ν) (i : Idx d) : 0 < shape ν 0 i := by
  rcases i with i|⟨i,j⟩
  · simp [shape]
  simp only [shape, Nat.cast_zero,sub_zero]
  split
  · have hi : (i.val : ℝ)+1 ≤ d := by exact_mod_cast i.isLt
    linarith
  norm_num

lemma Z_pos (ν : ℝ) (hv : (d:ℝ)-1 < ν) : 0 < Z d ν := by
  apply Finset.prod_pos
  intro i _
  have hi := shape_pos ν hv i
  have hg := Real.Gamma_pos_of_pos (show 0 < (shape ν 0 i + ((0:ℕ):ℝ))/2 by positivity)
  unfold factor
  apply mul_pos
  · split <;> norm_num
  positivity

lemma normed (ν : ℝ) (hv : (d:ℝ)-1 < ν) :
    (∀ x : Idx d → ℝ, 0 ≤ density ν x) ∧
    (∫ x : Idx d → ℝ, density ν x) = 1 := by
  have hz := Z_pos ν hv
  constructor
  · exact fun x => div_nonneg (wt_nonneg diagOnly (shape ν 0) x) hz.le
  change (∫ x : Idx d → ℝ, wt diagOnly (shape ν 0) x / Z d ν) = 1
  rw [integral_div, mass _ _ (shape_pos ν hv)]
  exact div_self hz.ne'

lemma vanish (x : Idx d → ℝ) (hx : diagProd x = 0) (b : Idx d → ℝ) :
    wt diagOnly b x = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (i,i)))
  simp [kernel,hi]

lemma cleared (x : Idx d → ℝ) (m : Fin d → ℝ) (ν lam : ℝ) (S : Mat d) (e : Expr d) :
    e.value (mean m lam S x) (precision S x) * density ν x =
    (eval x (e.numerator m lam S) * wt diagOnly (shape ν e.degree) x) / Z d ν := by
  change _ * (wt diagOnly (shape ν 0) x / Z d ν) = _
  by_cases hx : diagProd x = 0
  · simp [vanish x hx]
  rw [eval_num x hx, wt_shift x ν e.degree, ← mul_div_assoc, mul_assoc]

end JointMoments
end

noncomputable section
namespace JointMoments

variable {d : ℕ}

/-! A raw monomial cannot lose the pole along the last diagonal
hyperplane when d ≥ 2. We can test the individual factors at different
points of that hyperplane because its coordinate ring is a domain. -/

def cut (j : Fin d) : Poly d →+* Poly d :=
  eval₂Hom C (fun i => if i = Sum.inr (j,j) then 0 else X i)

lemma cut_nonzero (j : Fin d) (P : Poly d) (x : Idx d → ℝ)
    (hx : x (.inr (j,j)) = 0) (hp : eval x P ≠ 0) : cut j P ≠ 0 := by
  intro h
  have h' := congrArg (eval x) h
  rw [map_zero,cut,map_eval₂Hom] at h'
  have he : (fun i : Idx d => eval x (if i = Sum.inr (j,j) then 0 else X i)) = x := by
    funext i
    split
    · subst i
      simp [hx]
    simp
  rw [he, show (eval x).comp C = RingHom.id ℝ by ext a; simp] at h'
  exact hp h'

lemma cut_exp (j : Fin d) (P : Poly d) (hp : cut j P ≠ 0) :
    ∃ e ∈ P.support, e (.inr (j,j)) = 0 := by
  by_contra! h
  apply hp
  rw [cut,coe_eval₂Hom,eval₂_eq']
  apply Finset.sum_eq_zero
  intro e he
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (j,j))) (by simp [h e he]),mul_zero]

def joinVars (L : Mat d) (z : Fin d → ℝ) : Idx d → ℝ := Sum.elim z (fun p => L p.1 p.2)

lemma lower_join {L : Mat d} (hl : L.IsLowerTriangular) (z : Fin d → ℝ) :
    lower (joinVars L z) = L := by
  ext i j
  by_cases h : j ≤ i
  · simp [lower,joinVars,h]
  simp [lower,h, hl (show OrderDual.toDual j < OrderDual.toDual i from lt_of_not_ge h)]

lemma cut_precision (j : Fin d) (hj : 0 < j.val) (m : Fin d → ℝ) (lam : ℝ)
    (S : Mat d) (hS : S.det ≠ 0) (k l : Fin d) :
    cut j ((Expr.prec k l).numerator m lam S) ≠ 0 := by
  let t : Fin d := ⟨0, by omega⟩
  let B : Mat d := Matrix.of fun _ b => if b = t then 1 else 0
  let L := S.adjugate * B
  have hL (a b : Fin d) (h : b ≠ t) : L a b = 0 := by
    simp [L,Matrix.mul_apply,B,h]
  have ht : L.IsLowerTriangular := by
    intro a b h
    change a < b at h
    apply hL
    intro he
    subst b
    simp [t,Fin.lt_def] at h
  have hA : S * L = S.det • B := by
    rw [show L = _ from rfl, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  refine cut_nonzero j _ (joinVars L 0) (hL j j (by intro h; have ho := congrArg Fin.val h; simp [t] at ho; omega)) ?_
  rw [Expr.numerator, eval_precision, precision, lower_join ht, hA]
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · simp [B,hS]
  · intro i _ hi
    simp [B,hi]
  · simp

end JointMoments
end

noncomputable section
namespace JointMoments

variable {d : ℕ}

lemma turn_row (j : Fin d) (hj : ∀ k, k ≤ j)
    (S : Mat d) (hS : S.det ≠ 0) (i : Fin d) :
    ∃ T : Mat d, T.IsLowerTriangular ∧ (T.adjugate * S.adjugate) j i ≠ 0 := by
  by_cases h : S.adjugate j i = 0
  · obtain ⟨k,hk⟩ : ∃ k, S.adjugate k i ≠ 0 := by
      by_contra! hz
      have he : (S * S.adjugate) i i = 0 := by simp [Matrix.mul_apply,hz]
      simp [Matrix.mul_adjugate,hS] at he
    have hne : j ≠ k := by rintro rfl; exact hk h
    let T := Matrix.transvection j k (-1:ℝ)
    have ht : T.IsLowerTriangular := by
      intro a b hab
      change a < b at hab
      have hne' : a ≠ j := (hab.trans_le (hj b)).ne
      simp [T,transvection,hab.ne,hne'.symm]
    have he : T.adjugate = transvection j k 1 := by
      have hm : T * transvection j k 1 = 1 := by
        rw [show T = _ from rfl,transvection_mul_transvection_same _ _ hne]
        simp
      calc
        T.adjugate = T.adjugate * (T * transvection j k 1) := by rw [hm,Matrix.mul_one]
        _ = transvection j k 1 := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul]
          simp [T,det_transvection_of_ne _ _ hne]
    refine ⟨T,ht,?_⟩
    rw [he,transvection_mul_apply_same]
    simpa [h] using hk
  refine ⟨1,?_,by simpa using h⟩
  intro a b hab
  change a < b at hab
  exact Matrix.one_apply_ne hab.ne

lemma last_singular (j : Fin d) (hj : ∀ k, k ≤ j)
    (S : Mat d) (hS : S.det ≠ 0) (i : Fin d) :
    ∃ L : Mat d, L.IsLowerTriangular ∧ L j j = 0 ∧ (S * L).adjugate j i ≠ 0 := by
  obtain ⟨T,ht,he⟩ := turn_row j hj S hS i
  let v : Fin d → ℝ := fun k => if k = j then 0 else 1
  refine ⟨T * diagonal v, ?_, by simp [Matrix.mul_diagonal,v], ?_⟩
  · intro a b hab
    rw [Matrix.mul_diagonal,ht hab,zero_mul]
  rw [adjugate_mul_distrib,adjugate_mul_distrib,Matrix.mul_assoc,
    adjugate_diagonal,diagonal_mul]
  have h1 : ∏ k ∈ Finset.univ.erase j, v k = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    exact if_neg (Finset.mem_erase.mp hk).1
  rwa [h1,one_mul]

lemma cut_mean (j : Fin d) (hj : ∀ k, k ≤ j) (m : Fin d → ℝ)
    (lam : ℝ) (hl : 0 < lam) (S : Mat d) (hS : S.det ≠ 0) (i : Fin d) :
    cut j ((Expr.mu i).numerator m lam S) ≠ 0 := by
  obtain ⟨L,hL,hz,ha⟩ := last_singular j hj S hS i
  let x := joinVars L (Pi.single j 1)
  have hd : diagProd x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
  refine cut_nonzero j _ x hz ?_
  rw [Expr.numerator,map_add,map_mul,map_mul,eval_D,hd,mul_zero,zero_add,eval_C,eval_adj]
  change _ * (((S * lower (joinVars L (Pi.single j 1))).adjugateᵀ) *ᵥ Pi.single j 1) i ≠ 0
  rw [lower_join hL, Matrix.mulVec_single_one]
  exact mul_ne_zero (mul_ne_zero (by positivity) (inv_ne_zero hS)) ha

end JointMoments
end

noncomputable section
namespace JointMoments

variable {d : ℕ}

lemma raw_nonzero (j : Fin d) (hj : ∀ k, k ≤ j) (hp : 0 < j.val) (m : Fin d → ℝ)
    (lam : ℝ) (hl : 0 < lam) (S : Mat d) (hS : S.det ≠ 0) (e : Expr d) (hr : e.raw) :
    cut j (e.numerator m lam S) ≠ 0 := by
  induction e with
  | const c =>
    refine cut_nonzero j _ 0 rfl ?_
    rw [Expr.numerator,eval_C]
    exact hr
  | mu i => exact cut_mean j hj m lam hl S hS i
  | prec k l => exact cut_precision j hp m lam S hS k l
  | add => exact False.elim hr
  | mul p q ihp ihq =>
    rw [Expr.numerator,map_mul]
    exact mul_ne_zero (ihp hr.1) (ihq hr.2)

lemma raw_iff (hd : 2 ≤ d) (m : Fin d → ℝ) (ν lam : ℝ)
    (hl : 0 < lam) (S : Mat d) (hS : S.det ≠ 0) (e : Expr d) (hr : e.raw) :
    admissible ν e.degree (e.numerator m lam S) ↔ (e.degree : ℝ) < ν - d + 1 := by
  constructor
  · let j : Fin d := ⟨d-1,by omega⟩
    have hj : ∀ k, k ≤ j := fun k => by unfold j; rw [Fin.le_def]; simp; omega
    have hp : 0 < j.val := by simp [j];omega
    obtain ⟨a,ha,h0⟩ := cut_exp j _ (raw_nonzero j hj hp m lam hl S hS e hr)
    intro h
    have hn := h a ha (.inr (j,j))
    rw [h0] at hn
    simp [shape,j,Nat.cast_sub (by omega : 1 ≤ d)] at hn
    linarith
  intro hh a _ i
  have hi : 0 < shape ν e.degree i := by
    rcases i with i|⟨i,k⟩
    · simp [shape]
    simp only [shape]
    split
    · have hk : (i.val : ℝ)+1 ≤ d := by exact_mod_cast i.isLt
      linarith
    norm_num
  positivity

end JointMoments
end

open JointMoments

theorem OMA.solution : type_of% @OMA.S_mo_280106.main := by
  intro d ν lam S m hv hl hS
  obtain ⟨hn,hm⟩ := normed ν hv
  refine ⟨hn,hm,?_⟩
  intro e
  have hz := (Z_pos ν hv).ne'
  have he := evaluate diagOnly (shape ν e.degree) (e.numerator m lam S)
  dsimp only at he ⊢
  simp only [cleared,div_eq_mul_inv,integrable_mul_const_iff
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hz)), integral_mul_const]
  refine ⟨he.1,fun hi => ?_,fun hd hr => he.1.trans (raw_iff hd m ν lam hl S hS e hr)⟩
  rw [he.2 hi]
  exact (div_eq_mul_inv _ _).symm

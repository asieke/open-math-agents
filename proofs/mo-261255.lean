import OMAStatements.S_mo_261255

/-!
A uniform exponential gap for Will Sawin's subset-sum question.

Put z = cos θ. The normalized factor has square 1 + z. Its fourth power
is dominated, with a strict saving, by the product of
  1 + z,  (1 + z/2)²,  1 - cos(2θ)/20.
After multiplication over the frequencies we use arithmetic–geometric
mean. Each auxiliary product has integral at most that of the original
normalized square, by termwise domination of the Fourier coefficients.
There is no dissociation hypothesis and no restriction on the frequency size.
-/

open OMA.S_mo_261255 Real MeasureTheory

namespace SubsetSumGap

noncomputable def wave (d m : ℤ) (x : ℝ) :=
  Real.cos (((d * m : ℤ) : ℝ) * (2 * Real.pi) * x)

noncomputable def R (S : Finset ℕ) (t : ℝ) (d : ℤ) (x : ℝ) :=
  ∏ n ∈ S, (1 + t * wave d n x)

noncomputable def coeff (S : Finset ℕ) (t : ℝ) (d m : ℤ) :=
  ∫ x in (0 : ℝ)..1, R S t d x * wave d m x

lemma contR (S : Finset ℕ) (t : ℝ) (d : ℤ) : Continuous (R S t d) := by
  unfold R wave
  fun_prop

lemma intTerm (S : Finset ℕ) (t : ℝ) (d m : ℤ) :
    IntervalIntegrable (fun x => R S t d x * wave d m x) volume 0 1 := by
  apply Continuous.intervalIntegrable
  exact (contR S t d).mul (by unfold wave; fun_prop)

lemma base (t : ℝ) (d m : ℤ) (hd : d ≠ 0) :
    coeff ∅ t d m = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [coeff, R, wave, hm]
  have hc : ((d * m : ℤ) : ℝ) * (2 * π) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero hd hm) (by positivity)
  simp only [coeff, R, Finset.prod_empty, one_mul, wave, if_neg hm]
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_one,
    mul_zero, show ((d * m : ℤ) : ℝ) * (2 * π) = ((d * m * 2 : ℤ) : ℝ) * π by
      push_cast; ring, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]

lemma step (n : ℕ) (S : Finset ℕ) (hn : n ∉ S) (t : ℝ) (d m : ℤ) :
    coeff (insert n S) t d m = coeff S t d m +
      t / 2 * (coeff S t d (m + n) + coeff S t d (m - n)) := by
  have he (x : ℝ) : R (insert n S) t d x * wave d m x =
      R S t d x * wave d m x + t / 2 *
        (R S t d x * wave d (m + n) x + R S t d x * wave d (m - n) x) := by
    have hw : wave d (m + n) x + wave d (m - n) x = 2 * wave d m x * wave d n x := by
      unfold wave
      rw [Real.cos_add_cos]
      push_cast
      congr 3 <;> ring
    rw [show R (insert n S) t d x = (1 + t * wave d n x) * R S t d x by
          simp only [R, Finset.prod_insert hn], ← mul_add, hw]
    ring
  unfold coeff
  simp_rw [he]
  have h := (intTerm S t d (m + n)).add (intTerm S t d (m - n))
  rw [intervalIntegral.integral_add (intTerm S t d m) (h.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (intTerm S t d (m + n)) (intTerm S t d (m - n))]

lemma dominated (S : Finset ℕ) (t : ℝ) (ht : |t| ≤ 1) (d : ℤ) (hd : d ≠ 0) (m : ℤ) :
    |coeff S t d m| ≤ coeff S 1 1 m := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    rw [base _ _ _ hd, base _ _ _ one_ne_zero]
    split <;> simp
  | @insert n S hn ih =>
    rw [step n S hn, step n S hn]
    refine (abs_add_le _ _).trans (add_le_add (ih m) ?_)
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (by gcongr) ((abs_add_le _ _).trans
      (add_le_add (ih _) (ih _))) (abs_nonneg _) (by norm_num)

lemma intR (S : Finset ℕ) (t : ℝ) (ht : |t| ≤ 1) (d : ℤ) (hd : d ≠ 0) :
    (∫ x in (0 : ℝ)..1, R S t d x) ≤ ∫ x in (0 : ℝ)..1, R S 1 1 x := by
  simpa [coeff, wave] using (le_abs_self _).trans (dominated S t ht d hd 0)


lemma Rnonneg (S : Finset ℕ) (t : ℝ) (ht : |t| ≤ 1) (d : ℤ) (x : ℝ) :
    0 ≤ R S t d x := by
  apply Finset.prod_nonneg
  intro n _
  have h : |t * wave d n x| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp h).1]

lemma mag_sq (S : Finset ℕ) (x : ℝ) :
    magnitude S x ^ 2 = 2 ^ S.card * R S 1 1 x := by
  unfold magnitude R
  rw [← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro n _
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I, Complex.normSq_one, one_mul,
    Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  simp only [wave, Int.cast_natCast, one_mul]
  ring_nf

-- The slack is uniform over the whole interval, even at the endpoints.
lemma scalar (z : ℝ) (hz : |z| ≤ 1) :
    (1 + z) ^ 2 ≤ (999 / 1000 : ℝ) ^ 4 *
      ((1 + z) * (1 + z / 2) ^ 2 * (1 - (2 * z ^ 2 - 1) / 20)) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz
  have h1 : 1 / 4 ≤ (1 + z / 2) ^ 2 := by nlinarith [sq_nonneg (z + 1)]
  have h2 : (1 + z / 2) ^ 2 ≤ 9 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 5 + z by linarith)]
  have h3 : (1 + z) + 1 / 80 ≤ (1 + z / 2) ^ 2 * (1 - (2 * z ^ 2 - 1) / 20) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg z), sq_nonneg z]
  have h4 : 1 + z ≤ (999 / 1000 : ℝ) ^ 4 *
      ((1 + z / 2) ^ 2 * (1 - (2 * z ^ 2 - 1) / 20)) := by linarith
  have hh := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + z by linarith)
  ring_nf at hh ⊢
  exact hh

lemma fourth (S : Finset ℕ) (x : ℝ) :
    R S 1 1 x ^ 2 ≤ ((999 / 1000 : ℝ) ^ 4) ^ S.card *
      (R S 1 1 x * R S (1/2) 1 x ^ 2 * R S (-1/20) 2 x) := by
  unfold R
  rw [← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro n _
  have he : wave 2 n x = 2 * wave 1 n x ^ 2 - 1 := by
    unfold wave
    rw [← Real.cos_two_mul]
    push_cast
    congr 1
    ring
  rw [he]
  have h : |wave 1 n x| ≤ 1 := Real.abs_cos_le_one _
  have hh := scalar (wave 1 n x) h
  ring_nf at hh ⊢
  exact hh

lemma agm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ^ 2 * c ≤ ((a + 2 * b + c) / 4) ^ 4 := by
  have h : (a + c) / 2 * b ≤ ((a + 2 * b + c) / 4) ^ 2 := by
    nlinarith [sq_nonneg (a + c - 2 * b)]
  calc
    _ ≤ ((a + c) / 2 * b) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (a - c)) (sq_nonneg b)]
    _ ≤ (((a + 2 * b + c) / 4) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

noncomputable def majorant (S : Finset ℕ) (x : ℝ) :=
  (R S 1 1 x + 2 * R S (1/2) 1 x + R S (-1/20) 2 x) / 4

lemma pointwise (S : Finset ℕ) (x : ℝ) :
    magnitude S x ≤ (√2 * (999 / 1000)) ^ S.card * majorant S x := by
  have ha := Rnonneg S 1 (by norm_num) 1 x
  have hb := Rnonneg S (1/2) (by norm_num) 1 x
  have hc := Rnonneg S (-1/20) (by norm_num) 2 x
  have hp : 0 ≤ majorant S x := by unfold majorant; positivity
  have hi : R S 1 1 x ^ 2 ≤ ((999 / 1000 : ℝ) ^ 4) ^ S.card * majorant S x ^ 4 :=
    (fourth S x).trans (mul_le_mul_of_nonneg_left (agm _ _ _ ha hb hc) (by positivity))
  apply le_of_pow_le_pow_left₀ (show 4 ≠ (0 : ℕ) by decide) (by positivity)
  calc
    magnitude S x ^ 4 = (2 ^ S.card) ^ 2 * R S 1 1 x ^ 2 := by
      rw [← mul_pow, ← mag_sq]; ring
    _ ≤ (2 ^ S.card) ^ 2 * (((999 / 1000 : ℝ) ^ 4) ^ S.card * majorant S x ^ 4) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = _ := by
      have pow_swap (v : ℝ) (k l : ℕ) : (v ^ k) ^ l = (v ^ l) ^ k := by
        rw [← pow_mul, mul_comm k, pow_mul]
      rw [mul_pow, mul_pow, mul_pow, pow_swap 2 S.card 2, pow_swap (√2) S.card 4,
        pow_swap (999/1000) S.card 4,
        show (√2 : ℝ) ^ 4 = 2 ^ 2 by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]]
      ring

lemma intMajor (S : Finset ℕ) :
    (∫ x in (0 : ℝ)..1, majorant S x) ≤ ∫ x in (0 : ℝ)..1, R S 1 1 x := by
  have ia := (contR S 1 1).intervalIntegrable (0 : ℝ) 1 (μ := volume)
  have ib := (contR S (1/2) 1).intervalIntegrable (0 : ℝ) 1 (μ := volume)
  have ic := (contR S (-1/20) 2).intervalIntegrable (0 : ℝ) 1 (μ := volume)
  unfold majorant
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (ia.add (ib.const_mul _)) ic,
    intervalIntegral.integral_add ia (ib.const_mul _), intervalIntegral.integral_const_mul]
  linarith [intR S (1/2) (by norm_num) 1 (by norm_num),
    intR S (-1/20) (by norm_num) 2 (by norm_num)]

theorem exponential_saving (S : Finset ℕ) (C : ℝ)
    (h : (∫ x in (0 : ℝ)..1, magnitude S x ^ 2) ≤ C * 2 ^ S.card) :
    (∫ x in (0 : ℝ)..1, magnitude S x) ≤ (√2 * (999 / 1000)) ^ S.card * C := by
  have hc : Continuous (magnitude S) := by unfold magnitude; fun_prop
  have hm : Continuous (majorant S) := by unfold majorant R wave; fun_prop
  have hR : (∫ x in (0 : ℝ)..1, R S 1 1 x) ≤ C := by
    simp_rw [mag_sq] at h
    rw [intervalIntegral.integral_const_mul, mul_comm C] at h
    exact le_of_mul_le_mul_left h (by positivity)
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (√2 * (999 / 1000)) ^ S.card * majorant S x := by
      apply intervalIntegral.integral_mono (by norm_num)
        (hc.intervalIntegrable _ _) ((continuous_const.mul hm).intervalIntegrable _ _)
      exact pointwise S
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((intMajor S).trans hR) (by positivity)

lemma gap (C : ℝ) (hC : 0 < C) :
    ∃ K : ℕ, ∀ S : Finset ℕ, K ≤ S.card →
      (∫ x in (0 : ℝ)..1, magnitude S x ^ 2) ≤ C * 2 ^ S.card →
      (∫ x in (0 : ℝ)..1, magnitude S x) < (1 - 1 / 2) * √(C * 2 ^ S.card) := by
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - 1/2) * √C / C by
    apply div_pos _ hC; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hC))
    (show (999 / 1000 : ℝ) < 1 by norm_num)
  refine ⟨K, fun S hS h => (exponential_saving S C h).trans_lt ?_⟩
  have hs : (999 / 1000 : ℝ) ^ S.card * C < (1 - 1/2) * √C :=
    (lt_div_iff₀ hC).mp (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS) hK)
  have he : √((2 : ℝ) ^ S.card) = (√2) ^ S.card := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [Real.sqrt_mul hC.le, he, mul_pow, mul_assoc, ← mul_assoc (1 - 1/2 : ℝ),
    mul_comm _ ((√2) ^ S.card)]
  exact mul_lt_mul_of_pos_left hs (by positivity)

end SubsetSumGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261255.main) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨K,hK⟩ := SubsetSumGap.gap C hC
  obtain ⟨N,δ,S,_,_,_,hS,_,_,h₂,h₁⟩ := h (1/2) (by norm_num) K
  exact (hK S hS h₂).not_ge h₁

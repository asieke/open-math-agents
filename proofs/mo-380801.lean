import OMAStatements.S_mo_380801

open MeasureTheory Filter Topology OMA.S_mo_380801

namespace MO380801

lemma char_eq (n : ℤ) (t : ℝ) : char n t = Complex.exp (((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I) := by
  unfold char; push_cast; ring_nf

lemma norm_char (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  rw [char_eq]; exact Complex.norm_exp_ofReal_mul_I _

lemma char_add (a b : ℤ) (t : ℝ) : char (a + b) t = char a t * char b t := by
  unfold char; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma char_pow (a : ℤ) (k : ℕ) (t : ℝ) : char a t ^ k = char (a * k) t := by
  unfold char; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma continuous_char (a : ℤ) : Continuous (char a) := by
  unfold char; fun_prop

lemma integral_char (m : ℤ) : ∫ t in (0:ℝ)..1, char m t = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [char]
  · have hc : (-(2 * Real.pi * m) * Complex.I : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have := Real.pi_pos.ne'
      simp_all [Complex.I_ne_zero]
    have h1 : ∀ t : ℝ, char m t = Complex.exp ((-(2 * Real.pi * m) * Complex.I : ℂ) * t) := by
      intro t; unfold char; congr 1; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((-(2 * Real.pi * m) * Complex.I : ℂ) * ((1:ℝ):ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [← this]; congr 1; push_cast; ring
    rw [this]; simp

lemma denom_ne (z : ℂ) (hz : ‖z‖ ≠ 1) (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
  intro h
  apply hz
  have : char 1 t * z = 1 := by linear_combination -h
  have := congrArg norm this
  rwa [norm_mul, norm_char, one_mul, norm_one] at this

lemma J_in (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    ∫ t in (0:ℝ)..1, char (-(k:ℤ)) t / (1 - char 1 t * z) = z ^ k := by
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun (n : ℕ) t => char (-(k:ℤ)) t * (char 1 t * z) ^ n)
    (f := fun t => char (-(k:ℤ)) t / (1 - char 1 t * z))
    (fun n _ => ‖z‖ ^ n)
    (fun n => by
      apply Continuous.aestronglyMeasurable
      exact (continuous_char _).mul (((continuous_char _).mul continuous_const).pow _))
    (fun n => Filter.Eventually.of_forall fun t _ => by
      rw [norm_mul, norm_char, norm_pow, norm_mul, norm_char]; simp)
    (Filter.Eventually.of_forall fun t _ => summable_geometric_of_lt_one (norm_nonneg _) hz)
    (by simp)
    (Filter.Eventually.of_forall fun t _ => by
      have hn : ‖char 1 t * z‖ < 1 := by rw [norm_mul, norm_char, one_mul]; exact hz
      have := (hasSum_geometric_of_norm_lt_one hn).mul_left (char (-(k:ℤ)) t)
      simpa [div_eq_mul_inv] using this)
  have hint : ∀ n : ℕ, ∫ t in (0:ℝ)..1, char (-(k:ℤ)) t * (char 1 t * z) ^ n
      = z ^ n * if n = k then 1 else 0 := by
    intro n
    have : ∀ t, char (-(k:ℤ)) t * (char 1 t * z) ^ n = z ^ n * char ((n:ℤ) - k) t := by
      intro t
      rw [mul_pow, char_pow, one_mul, sub_eq_add_neg, char_add]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_char]
    congr 1
    by_cases h : n = k
    · simp [h]
    · simp [h, sub_eq_zero]
  simp_rw [hint] at hs
  have h2 : HasSum (fun n : ℕ => z ^ n * if n = k then 1 else 0) (z ^ k) := by
    have := hasSum_ite_eq k (z ^ k)
    convert this using 1
    funext n; split_ifs with h <;> simp [h]
  exact hs.unique h2

lemma J_out (k : ℕ) (z : ℂ) (hz : 1 < ‖z‖) :
    ∫ t in (0:ℝ)..1, char (-(k:ℤ)) t / (1 - char 1 t * z) = 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
  have hzi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun (n : ℕ) t => -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹) ^ (n+1)))
    (f := fun t => char (-(k:ℤ)) t / (1 - char 1 t * z))
    (fun n _ => ‖z⁻¹‖ ^ (n+1))
    (fun n => by
      apply Continuous.aestronglyMeasurable
      exact ((continuous_char _).mul (((continuous_char _).mul continuous_const).pow _)).neg)
    (fun n => Filter.Eventually.of_forall fun t _ => by
      rw [norm_neg, norm_mul, norm_char, norm_pow, norm_mul, norm_char]; simp)
    (Filter.Eventually.of_forall fun t _ =>
      ((summable_geometric_of_lt_one (norm_nonneg _) hzi).mul_left ‖z⁻¹‖).congr (fun n => by ring))
    (by simp)
    (Filter.Eventually.of_forall fun t _ => by
      have hn : ‖char (-1) t * z⁻¹‖ < 1 := by rw [norm_mul, norm_char, one_mul]; exact hzi
      have := ((hasSum_geometric_of_norm_lt_one hn).mul_left
        (-(char (-(k:ℤ)) t * (char (-1) t * z⁻¹))))
      have hu : char 1 t ≠ 0 := by
        intro h; have := norm_char 1 t; rw [h, norm_zero] at this; exact zero_ne_one this
      have hw : char (-1) t = (char 1 t)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [← char_add]; simp [char]
      have hd := denom_ne z hz.ne' t
      have e1 : char (-(k:ℤ)) t / (1 - char 1 t * z)
          = -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹)) * (1 - char (-1) t * z⁻¹)⁻¹ := by
        have hd2 : char 1 t * z - 1 ≠ 0 := by
          intro h; apply hd; linear_combination -h
        rw [hw]
        field_simp
        ring_nf
      rw [e1]
      have eqf : (fun n : ℕ => -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹) ^ (n+1)))
          = (fun i : ℕ => -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹)) * (char (-1) t * z⁻¹) ^ i) := by
        funext n; ring
      rw [eqf]; exact this)
  have hint : ∀ n : ℕ, ∫ t in (0:ℝ)..1, -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹) ^ (n+1)) = 0 := by
    intro n
    have : ∀ t, -(char (-(k:ℤ)) t * (char (-1) t * z⁻¹) ^ (n+1))
        = -(z⁻¹ ^ (n+1)) * char (-(k:ℤ) + (-1) * ((n+1 : ℕ) : ℤ)) t := by
      intro t
      rw [mul_pow, char_pow, char_add]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_char, if_neg]
    · simp
    · push_cast; omega
  simp_rw [hint] at hs
  exact hs.unique hasSum_zero

def rs : ℕ → ℕ → ℂ × ℂ
  | 0, _ => (1, 1)
  | k+1, i => if i < 2 ^ k then ((rs k i).1, (rs k i).1)
      else ((rs k (i - 2 ^ k)).2, -(rs k (i - 2 ^ k)).2)

lemma rs_sq : ∀ k i, (rs k i).1 ^ 2 = 1 ∧ (rs k i).2 ^ 2 = 1 := by
  intro k
  induction k with
  | zero => intro i; simp [rs]
  | succ k ih =>
    intro i
    simp only [rs]
    split_ifs
    · exact ⟨(ih i).1, (ih i).1⟩
    · exact ⟨(ih _).2, by rw [neg_sq]; exact (ih _).2⟩

noncomputable def PA (k : ℕ) (x : ℂ) : ℂ := ∑ i ∈ Finset.range (2 ^ k), (rs k i).1 * x ^ i
noncomputable def PB (k : ℕ) (x : ℂ) : ℂ := ∑ i ∈ Finset.range (2 ^ k), (rs k i).2 * x ^ i

lemma PA_succ (k : ℕ) (x : ℂ) : PA (k+1) x = PA k x + x ^ (2 ^ k) * PB k x := by
  unfold PA PB
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; simp [rs, hi]
  · apply Finset.sum_congr rfl; intro i hi
    simp [rs, pow_add]; ring

lemma PB_succ (k : ℕ) (x : ℂ) : PB (k+1) x = PA k x - x ^ (2 ^ k) * PB k x := by
  unfold PA PB
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; simp [rs, hi]
  · apply Finset.sum_congr rfl; intro i hi
    simp [rs, pow_add]; ring

lemma PAB_norm (x : ℂ) (hx : ‖x‖ = 1) : ∀ k, ‖PA k x‖ ^ 2 + ‖PB k x‖ ^ 2 = 2 ^ (k+1) := by
  intro k
  induction k with
  | zero => simp [PA, PB, rs]; norm_num
  | succ k ih =>
    rw [PA_succ, PB_succ]
    have := parallelogram_law_with_norm ℝ (PA k x) (x ^ (2 ^ k) * PB k x)
    rw [norm_mul (x ^ (2 ^ k)), norm_pow, hx, one_pow, one_mul] at this
    rw [pow_succ 2 (k+1), ← ih]
    nlinarith [this]

lemma PA_le (x : ℂ) (hx : ‖x‖ = 1) (k : ℕ) : ‖PA k x‖ ^ 2 ≤ 2 ^ (k+1) := by
  have := PAB_norm x hx k
  nlinarith [sq_nonneg ‖PB k x‖]

noncomputable def cN (n : ℕ) : ℂ :=
  if n < 2 * 16 ^ (Nat.log 16 n) then (rs (4 * Nat.log 16 n) (n - 16 ^ Nat.log 16 n)).1 / 2 ^ (Nat.log 16 n)
  else 0

noncomputable def cZ (n : ℤ) : ℂ := if 0 ≤ n then cN n.toNat else 0

lemma norm_rs1 (k i : ℕ) : ‖(rs k i).1‖ = 1 := by
  have h := (rs_sq k i).1
  have : ‖(rs k i).1‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
  nlinarith [norm_nonneg (rs k i).1]

lemma norm_cN_le (n : ℕ) : ‖cN n‖ ≤ 1 / 2 ^ (Nat.log 16 n) := by
  unfold cN
  split_ifs
  · rw [norm_div, norm_rs1, norm_pow]; simp
  · simp

lemma norm_cN_le_one (n : ℕ) : ‖cN n‖ ≤ 1 := by
  refine (norm_cN_le n).trans ?_
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

lemma cN_block (j i : ℕ) (hi : i < 16 ^ j) : cN (16 ^ j + i) = (rs (4 * j) i).1 / 2 ^ j := by
  have hl : Nat.log 16 (16 ^ j + i) = j := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  unfold cN
  rw [hl, if_pos (by omega)]
  congr 3; omega

lemma test_sum (j : ℕ) : ∑ i ∈ Finset.range (2 ^ (4 * j)), (rs (4 * j) i).1 * cN (16 ^ j + i)
    = (16 ^ j : ℂ) / 2 ^ j := by
  have h16 : (2:ℕ) ^ (4 * j) = 16 ^ j := by rw [pow_mul]; norm_num
  rw [h16]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ) / 2 ^ j)]
  · simp [div_eq_mul_inv]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [cN_block j i hi, mul_div_assoc', ← sq, (rs_sq _ _).1]

lemma cN_small (J n : ℕ) (hn : 16 ^ J ≤ n) : ‖cN n‖ ≤ 1 / 2 ^ J := by
  refine (norm_cN_le n).trans ?_
  have : J ≤ Nat.log 16 n := Nat.le_log_of_pow_le (by norm_num) hn
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) this


noncomputable def phi (m : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range m, cN k * char (-(k:ℤ)) t

lemma phi_cont (m : ℕ) : Continuous (phi m) := by
  unfold phi; exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_char _)

lemma cauchy_phi (m : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (phi m) z = ∑ k ∈ Finset.range m,
      cN k * ∫ t in (0:ℝ)..1, char (-(k:ℤ)) t / (1 - char 1 t * z) := by
  unfold cauchyT phi
  simp only [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro k _
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul]
  · intro k _
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul (continuous_char _)).div
      (continuous_const.sub ((continuous_char _).mul continuous_const)) (denom_ne z hz)

lemma cauchy_phi_in (m : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    cauchyT 1 (phi m) z = ∑ k ∈ Finset.range m, cN k * z ^ k := by
  rw [cauchy_phi m z hz.ne]
  apply Finset.sum_congr rfl; intro k _
  rw [J_in k z hz]

lemma cauchy_phi_out (m : ℕ) (z : ℂ) (hz : 1 < ‖z‖) : cauchyT 1 (phi m) z = 0 := by
  rw [cauchy_phi m z hz.ne']
  apply Finset.sum_eq_zero; intro k _
  rw [J_out k z hz, mul_zero]

lemma coeff_phi (m : ℕ) (n : ℤ) :
    coeff (phi m) n = ∑ k ∈ Finset.range m, cN k * if n = (k:ℤ) then 1 else 0 := by
  unfold coeff phi
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro k _
    have : ∀ t, char n t * (cN k * char (-(k:ℤ)) t) = cN k * char (n - k) t := by
      intro t; rw [sub_eq_add_neg, char_add]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_char]
    congr 1
    simp [sub_eq_zero]
  · intro k _
    apply Continuous.intervalIntegrable
    exact (continuous_char _).mul (continuous_const.mul (continuous_char _))

lemma coeff_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖cZ n - coeff (phi m) n‖ ≤ ε := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  refine ⟨16 ^ J, fun m hm n => ?_⟩
  rw [coeff_phi]
  have hJ' : 1 / 2 ^ J ≤ ε := by
    rw [one_div_pow] at hJ; exact hJ.le
  by_cases hn : 0 ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, by omega⟩
    have hs : ∑ k ∈ Finset.range m, cN k * (if (n':ℤ) = (k:ℤ) then 1 else 0)
        = if n' ∈ Finset.range m then cN n' else 0 := by
      simp_rw [Nat.cast_inj, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [hs]
    unfold cZ
    simp only [Nat.cast_nonneg, if_true, Int.toNat_natCast]
    split_ifs with h
    · simp; exact hε.le
    · rw [sub_zero]
      rw [Finset.mem_range] at h
      exact (cN_small J n' (by omega)).trans hJ'
  · have hs : ∑ k ∈ Finset.range m, cN k * (if n = (k:ℤ) then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg (by omega), mul_zero]
    rw [hs]; unfold cZ; rw [if_neg hn]; simp; exact hε.le

lemma T_bound (j : ℕ) (t : ℝ) :
    ‖∑ i ∈ Finset.range (2 ^ (4 * j)), (rs (4 * j) i).1 * char ((16 ^ j + i : ℕ) : ℤ) t‖ ^ 2
      ≤ 2 ^ (4 * j + 1) := by
  have : ∑ i ∈ Finset.range (2 ^ (4 * j)), (rs (4 * j) i).1 * char ((16 ^ j + i : ℕ) : ℤ) t
      = char ((16 ^ j : ℕ) : ℤ) t * PA (4 * j) (char 1 t) := by
    unfold PA
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_add, char_add, char_pow, one_mul]; ring
  rw [this, norm_mul, norm_char, one_mul]
  exact PA_le _ (norm_char 1 t) _

lemma not_measure (ν : Measure ℝ) (h : ℝ → ℂ) [IsFiniteMeasure ν] (hh : Integrable h ν)
    (hc : ∀ n : ℤ, cZ n = ∫ t, char n t * h t ∂ν) : False := by
  have hint : ∀ n : ℤ, Integrable (fun t => char n t * h t) ν := fun n =>
    hh.bdd_mul (c := 1) (continuous_char n).aestronglyMeasurable
      (ae_of_all _ fun t => (norm_char n t).le)
  set C := ∫ t, ‖h t‖ ∂ν
  have key : ∀ j : ℕ, ((16:ℝ) ^ j / 2 ^ j) ^ 2 ≤ 2 ^ (4 * j + 1) * C ^ 2 := by
    intro j
    set B := Real.sqrt (2 ^ (4 * j + 1))
    have hB : ∀ t, ‖∑ i ∈ Finset.range (2 ^ (4 * j)),
        (rs (4 * j) i).1 * char ((16 ^ j + i : ℕ) : ℤ) t‖ ≤ B := by
      intro t
      have := Real.abs_le_sqrt (T_bound j t)
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    have e1 : ∫ t, (∑ i ∈ Finset.range (2 ^ (4 * j)),
        (rs (4 * j) i).1 * char ((16 ^ j + i : ℕ) : ℤ) t) * h t ∂ν = (16 ^ j : ℂ) / 2 ^ j := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum]
      · rw [← test_sum j]
        apply Finset.sum_congr rfl; intro i _
        simp_rw [mul_assoc]
        rw [integral_const_mul, ← hc]
        congr 1
      · intro i _
        simp_rw [mul_assoc]
        exact (hint _).const_mul _
    have e2 : ‖∫ t, (∑ i ∈ Finset.range (2 ^ (4 * j)),
        (rs (4 * j) i).1 * char ((16 ^ j + i : ℕ) : ℤ) t) * h t ∂ν‖ ≤ B * C := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hh.norm.const_mul B)
      refine ae_of_all _ fun t => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)
    rw [e1] at e2
    have e3 : ‖(16 ^ j : ℂ) / 2 ^ j‖ = (16:ℝ) ^ j / 2 ^ j := by
      rw [norm_div, norm_pow, norm_pow]; norm_num
    rw [e3] at e2
    have hC : 0 ≤ C := integral_nonneg fun t => norm_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hsq : B ^ 2 = 2 ^ (4 * j + 1) := Real.sq_sqrt (by positivity)
    calc ((16:ℝ) ^ j / 2 ^ j) ^ 2 ≤ (B * C) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) e2
      _ = 2 ^ (4 * j + 1) * C ^ 2 := by rw [mul_pow, hsq]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * C ^ 2) (by norm_num : (1:ℝ) < 4)
  have := key j
  have e : ((16:ℝ) ^ j / 2 ^ j) ^ 2 = 4 ^ j * (16 ^ j) := by
    have h8 : (16:ℝ) ^ j / 2 ^ j = 8 ^ j := by
      rw [div_eq_iff (by positivity), ← mul_pow]; norm_num
    rw [h8, sq, ← mul_pow, ← mul_pow]; norm_num
  have e' : (2:ℝ) ^ (4 * j + 1) = 2 * 16 ^ j := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [e, e'] at this
  have h16 : (0:ℝ) < 16 ^ j := by positivity
  nlinarith

end MO380801

open MO380801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro H
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨ν, h, hν, hh, hc⟩ := H 1 2 phi cZ (fun z => ∑' k, cN k * z ^ k) (fun _ => 0)
    one_pos (by norm_num)
    (fun m => by
      apply MemLp.of_bound (phi_cont m).aestronglyMeasurable (m : ℝ)
      refine ae_of_all _ fun t => ?_
      unfold phi
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range m, ‖cN k * char (-(k:ℤ)) t‖
          ≤ ∑ k ∈ Finset.range m, (1:ℝ) := by
            apply Finset.sum_le_sum; intro k _
            rw [norm_mul, norm_char, mul_one]; exact norm_cN_le_one k
        _ = m := by simp)
    (fun K hK hKs => by
      obtain ⟨r, hr, hKr⟩ := exists_pos_lt_subset_ball one_pos hK.isClosed hKs
      have hu := tendstoUniformlyOn_tsum_nat (f := fun k (z : ℂ) => cN k * z ^ k) (u := fun n => r ^ n)
        (summable_geometric_of_lt_one hr.1.le hr.2) (s := K)
        (fun n z hz => by
          have hz' : ‖z‖ < r := by simpa using hKr hz
          rw [norm_mul, norm_pow]
          calc ‖cN n‖ * ‖z‖ ^ n ≤ 1 * r ^ n := by
                apply mul_le_mul (norm_cN_le_one n) (pow_le_pow_left₀ (norm_nonneg _) hz'.le n)
                  (by positivity) (by norm_num)
            _ = r ^ n := one_mul _)
      refine hu.congr (Filter.Eventually.of_forall fun m z hz => ?_)
      have hz1 : ‖z‖ < 1 := by simpa using hKs hz
      exact (cauchy_phi_in m z hz1).symm)
    (fun K hK hKs => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Filter.Eventually.of_forall fun m z hz => ?_
      rw [cauchy_phi_out m z (hKs hz)]
      simpa using hε)
    (fun ε hε => coeff_bound ε hε)
  exact not_measure ν h hh hc

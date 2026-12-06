import OMAStatements.S_mo_149604

open OMA.S_mo_149604

lemma oma_hasDeriv_expsum (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ k ih =>
    have h2 : HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k + 1).factorial : ℝ))
        (t ^ k / (k.factorial : ℝ)) t := by
      have := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have := ih.add h2
    have e1 : (fun t : ℝ => ∑ j ∈ Finset.range (k + 1 + 1), t ^ j / (j.factorial : ℝ)) =
        fun t => (∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)) +
          t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      funext t; rw [Finset.sum_range_succ _ (k + 1)]
    rw [e1, Finset.sum_range_succ _ k]
    exact this

lemma oma_P_eq (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero => simp [P]
  | succ k =>
    simp only [P]
    have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt
        (fun x : ℝ => -(Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)))
        (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        have := (hasDerivAt_neg x).exp
        simpa using this
      have h3 : HasDerivAt
          (fun x : ℝ => -(Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)))
          (-(-Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ) +
            Real.exp (-x) * ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ))) x :=
        (h1.mul (oma_hasDeriv_expsum k x)).neg
      refine h3.congr_deriv ?_
      rw [Finset.sum_range_succ]
      ring
    have hi : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ))
        MeasureTheory.volume 0 t := by
      apply Continuous.intervalIntegrable
      fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have h4 : ∫ x in (0:ℝ)..t, Real.exp (-x) * x ^ k = (k.factorial : ℝ) *
        ∫ x in (0:ℝ)..t, Real.exp (-x) * x ^ k / (k.factorial : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h4, this, Real.Gamma_nat_eq_factorial]
    have h0 : ∑ j ∈ Finset.range (k + 1), (0:ℝ) ^ j / (j.factorial : ℝ) = 1 := by
      rw [Finset.sum_range_succ']; simp
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [neg_zero, Real.exp_zero, h0]
    field_simp
    ring

lemma oma_sum_nonneg (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  apply Finset.sum_nonneg; intro j _; positivity

lemma oma_P_nonneg (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ P k t := by
  rw [oma_P_eq]
  have h1 := Real.sum_le_exp_of_nonneg ht k
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  nlinarith

lemma oma_P_le_one (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : P k t ≤ 1 := by
  rw [oma_P_eq]
  have h0 := oma_sum_nonneg k t ht
  have := Real.exp_pos (-t)
  nlinarith [mul_nonneg this.le h0]

lemma oma_lower (k m : ℕ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hk : k ≤ m) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ P k t := by
  rw [oma_P_eq]
  have hrm : 0 < r ^ m := by positivity
  have key : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (r * t) / r ^ m := by
    rw [le_div_iff₀ hrm]
    calc (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) * r ^ m
        = ∑ j ∈ Finset.range k, t ^ j * r ^ m / (j.factorial : ℝ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ j ∈ Finset.range k, (r * t) ^ j / (j.factorial : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
          have hh : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hj'
          rw [mul_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ t ^ j := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hh this]
      _ ≤ Real.exp (r * t) := Real.sum_le_exp_of_nonneg (by positivity) k
  have e : Real.exp (t * (r - 1)) = Real.exp (-t) * Real.exp (r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, mul_div_assoc]
  have := Real.exp_pos (-t)
  nlinarith [mul_le_mul_of_nonneg_left key this.le]

lemma oma_tail (k m : ℕ) (t s : ℝ) (ht : 0 < t) (hs : 1 ≤ s) (hk : m + 1 ≤ k) :
    Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (s * t) / s ^ (m + 1) := by
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s ^ (m + 1) := by positivity
  have hA := Real.summable_pow_div_factorial t
  have hB : Summable (fun n : ℕ => (s * t) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (s * t)
  have hB' : Summable (fun n : ℕ => (s * t) ^ n / (n.factorial : ℝ) / s ^ (m + 1)) :=
    hB.div_const _
  have eexp : ∀ x : ℝ, Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    intro x
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h1 := hA.sum_add_tsum_nat_add k
  have h2 := hB'.sum_add_tsum_nat_add k
  have h3 : ∑' n : ℕ, (s * t) ^ n / (n.factorial : ℝ) / s ^ (m + 1) =
      Real.exp (s * t) / s ^ (m + 1) := by
    rw [tsum_div_const, ← eexp]
  have h4 : 0 ≤ ∑ n ∈ Finset.range k, (s * t) ^ n / (n.factorial : ℝ) / s ^ (m + 1) := by
    apply Finset.sum_nonneg; intro j _; positivity
  have h5 : ∑' n : ℕ, t ^ (n + k) / ((n + k).factorial : ℝ) ≤
      ∑' n : ℕ, (s * t) ^ (n + k) / ((n + k).factorial : ℝ) / s ^ (m + 1) := by
    apply Summable.tsum_le_tsum
    · intro n
      have hp : s ^ (m + 1) ≤ s ^ (n + k) := pow_le_pow_right₀ hs (by omega)
      have hf : (0 : ℝ) < ((n + k).factorial : ℝ) := by positivity
      rw [mul_pow, div_div, div_le_div_iff₀ hf (by positivity)]
      have h0 : 0 ≤ t ^ (n + k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hp h0, hf]
    · exact (summable_nat_add_iff k).mpr hA
    · exact (summable_nat_add_iff k).mpr hB'
  rw [eexp t]
  linarith

lemma oma_upper (k m : ℕ) (t s : ℝ) (ht : 0 < t) (hs : 1 ≤ s) (hk : m + 1 ≤ k) :
    P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  rw [oma_P_eq]
  have h := oma_tail k m t s ht hs hk
  have e : Real.exp (t * (s - 1)) = Real.exp (-t) * Real.exp (s * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have := Real.exp_pos (-t)
  rw [e, mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left h this.le]

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a t ht
    unfold S
    apply Finset.sum_congr rfl
    intro k _
    rw [oma_P_eq]
  · have e1 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9; linarith
    have e2 : 11 / 5 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hS : ∀ a : ℝ, S 2 a 1 = 1 + 2 * a + a ^ 2 - (2 * a + 2 * a ^ 2) * Real.exp (-1) := by
      intro a
      simp [S, Finset.sum_range_succ, oma_P_eq, Nat.choose, Nat.factorial]
      ring
    have hB : ∀ a : ℝ, binomCut 2 1 a = 1 + 2 * a := by
      intro a
      simp [binomCut, Finset.sum_filter, Finset.sum_range_succ, Nat.choose]
    have hi : Real.exp (-1) = 1 / Real.exp 1 := by
      rw [Real.exp_neg]; simp
    have hp := Real.exp_pos 1
    constructor
    · rw [hS, hB, hi]
      have : (2 * 1 + 2 * 1 ^ 2) * (1 / Real.exp 1) > 1 := by
        rw [gt_iff_lt, ← sub_pos]
        have : (2 * 1 + 2 * 1 ^ 2) * (1 / Real.exp 1) - 1 = (4 - Real.exp 1) / Real.exp 1 := by
          field_simp; ring
        rw [this]; apply div_pos <;> linarith
      nlinarith
    · rw [hS, hB, hi]
      have : (2 * 10 + 2 * 10 ^ 2) * (1 / Real.exp 1) < 100 := by
        rw [← sub_pos]
        have : 100 - (2 * 10 + 2 * 10 ^ 2) * (1 / Real.exp 1) = (100 * Real.exp 1 - 220) / Real.exp 1 := by
          field_simp
          ring
        rw [this]; apply div_pos <;> linarith
      nlinarith
  · intro n m a t r s ha ht hr hr1 hs
    have hw : ∀ k, 0 ≤ (n.choose k : ℝ) * a ^ k := fun k => by positivity
    have hs0 : 0 < s := by linarith
    have hE : 0 ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by positivity
    have hsum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k = (1 + a) ^ n := by
      rw [show (1 + a) ^ n = (a + 1) ^ n by ring, add_pow]; apply Finset.sum_congr rfl; intro k _; simp; ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun k => k ≤ m) (fun k => (n.choose k : ℝ) * a ^ k)
    have hsplit2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * P k t =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k * P k t +
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k * P k t :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hB : binomCut n m a = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
        (n.choose k : ℝ) * a ^ k := rfl
    constructor
    · unfold S
      rw [hsplit2]
      have h1 : (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k * P k t := by
        rw [hB, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ m := (Finset.mem_filter.mp hk).2
        have := oma_lower k m t r ht hr hr1 hk'
        nlinarith [hw k]
      have h2 : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * P k t := by
        apply Finset.sum_nonneg; intro k _
        exact mul_nonneg (hw k) (oma_P_nonneg k t ht.le)
      linarith
    · unfold S
      rw [hsplit2]
      have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (n.choose k : ℝ) * a ^ k * P k t ≤ binomCut n m a := by
        rw [hB]
        apply Finset.sum_le_sum
        intro k hk
        have := oma_P_le_one k t ht.le
        nlinarith [hw k]
      have h2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * P k t ≤
          Real.exp (t * (s - 1)) / s ^ (m + 1) * ((1 + a) ^ n - binomCut n m a) := by
        have : (1 + a) ^ n - binomCut n m a = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
            (n.choose k : ℝ) * a ^ k := by
          rw [← hsum, hB]; linarith
        rw [this, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : ¬ k ≤ m := (Finset.mem_filter.mp hk).2
        have := oma_upper k m t s ht hs (by omega)
        nlinarith [hw k]
      linarith

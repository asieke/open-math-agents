import OMAStatements.S_mo_361276
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

lemma OMA.mo361276S_succ (b : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 / b) ^ (j + 1))
      = ((∑ j ∈ Finset.range k, (1 / b) ^ (j + 1)) + 1) / b := by
  rw [Finset.sum_range_succ']
  simp only [zero_add, pow_one]
  rw [div_eq_mul_one_div ((∑ j ∈ Finset.range k, (1 / b) ^ (j + 1)) + 1) b, add_mul,
    Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) (by ring)

lemma OMA.mo361276_iter (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) :
    ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      (fun y : ℝ => (y / a) ^ (1 / b))^[k] x = a ^ (-(∑ j ∈ Finset.range k, (1 / b) ^ (j + 1))) * x ^ ((1 / b) ^ k) := by
  intro k
  induction k with
  | zero => intro x hx; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ih x hx]
    show (a ^ (-(∑ j ∈ Finset.range k, (1 / b) ^ (j + 1))) * x ^ ((1 / b) ^ k) / a) ^ (1 / b) = _
    have h1 : a ^ (-(∑ j ∈ Finset.range k, (1 / b) ^ (j + 1))) * x ^ ((1 / b) ^ k) / a
        = a ^ (-(∑ j ∈ Finset.range k, (1 / b) ^ (j + 1)) - 1) * x ^ ((1 / b) ^ k) := by
      rw [Real.rpow_sub_one ha.ne']; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hx.le, pow_succ]
    congr 2
    rw [OMA.mo361276S_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  -- existence of b
  have hcont : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1)
      ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2) := by
    simp only [one_pow, Set.mem_Icc]
    refine ⟨by norm_num, ?_⟩
    have : (2:ℝ) ^ n ≥ 2 := by
      calc (2:ℝ) ^ n ≥ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hn
        _ = 2 := by norm_num
    rw [pow_succ]; linarith
  obtain ⟨b, ⟨hb1, hb2⟩, hbroot⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  simp only at hbroot
  have hb : 0 < b := by linarith
  set s := (∑ j ∈ Finset.range n, (1 / b) ^ (j + 1)) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨b ^ (-1 / (1 + s)), b, Real.rpow_pos_of_pos hb _, hb, hbroot, ?_, ?_, ?_⟩
  · intro x hx
    have ha : 0 < b ^ (-1 / (1 + s)) := Real.rpow_pos_of_pos hb _
    rw [mul_div_cancel_left₀ _ ha.ne', one_div, Real.rpow_rpow_inv hx.le hb.ne']
  · intro y hy
    have ha : 0 < b ^ (-1 / (1 + s)) := Real.rpow_pos_of_pos hb _
    rw [one_div, Real.rpow_inv_rpow (by positivity) hb.ne', mul_div_cancel₀ _ ha.ne']
  · intro x hx
    have ha : 0 < b ^ (-1 / (1 + s)) := Real.rpow_pos_of_pos hb _
    rw [OMA.mo361276_iter _ b ha hb n x hx]
    have hd := (Real.hasDerivAt_rpow_const (p := b) (x := x) (Or.inl hx.ne')).const_mul
      (b ^ (-1 / (1 + s)))
    suffices heq : (b ^ (-1 / (1 + s))) ^ (-s) * x ^ ((1 / b) ^ n)
        = b ^ (-1 / (1 + s)) * (b * x ^ (b - 1)) by
      rw [← hs, heq]; exact hd
    have hexp : (1 / b) ^ n = b - 1 := by
      have hbn : b ^ n * (b - 1) = 1 := by rw [pow_succ] at hbroot; linarith
      rw [one_div, inv_pow]
      have : b ^ n ≠ 0 := by positivity
      field_simp
      linarith
    rw [hexp, ← Real.rpow_mul hb.le, ← mul_assoc]
    congr 1
    conv_rhs => rw [show b ^ (-1 / (1 + s)) * b = b ^ (-1 / (1 + s)) * b ^ (1:ℝ) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_add hb]
    congr 1
    field_simp
    ring

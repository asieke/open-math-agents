import OMAStatements.S_arxiv_2509_03065

namespace OMA.P2509

open ProbabilityTheory MeasureTheory Real
open scoped NNReal Nat

/-- The Poisson(1) weights sum to one. -/
theorem hasSum_w : HasSum (fun n : ℕ => exp (-1) / (n ! : ℝ)) 1 := by
  have h := hasSum_one_poissonMeasure 1
  simpa using h

/-- Factorial moments of Poisson(1) are all equal to one. -/
theorem hasSum_desc (k : ℕ) :
    HasSum (fun n : ℕ => exp (-1) / (n ! : ℝ) * (n.descFactorial k : ℝ)) 1 := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, exp (-1) / (i ! : ℝ) * (i.descFactorial k : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [h0, sub_zero]
  have hfun : (fun m : ℕ => exp (-1) / ((m + k) ! : ℝ) * ((m + k).descFactorial k : ℝ))
      = (fun m : ℕ => exp (-1) / (m ! : ℝ)) := by
    funext m
    have h1 : ((m + k) ! : ℝ) = (m ! : ℝ) * ((m + k).descFactorial k : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k m)
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h.symm
    have h2 : ((m + k).descFactorial k : ℝ) ≠ 0 := by
      have h := Nat.descFactorial_pos.mpr (Nat.le_add_left k m)
      exact_mod_cast h.ne'
    have h3 : (m ! : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos m).ne'
    rw [h1]
    field_simp
  rw [hfun]
  exact hasSum_w

theorem integral_desc_sum (f : ℕ → ℝ) (c : ℕ → ℝ) (N : ℕ)
    (hf : ∀ n : ℕ, f n = ∑ k ∈ Finset.range N, c k * (n.descFactorial k : ℝ)) :
    ∫ n, f n ∂(poissonMeasure 1) = ∑ k ∈ Finset.range N, c k := by
  rw [integral_poissonMeasure]
  apply HasSum.tsum_eq
  have h : HasSum (fun n : ℕ => ∑ k ∈ Finset.range N,
      c k * (exp (-1) / (n ! : ℝ) * (n.descFactorial k : ℝ)))
      (∑ k ∈ Finset.range N, c k * 1) :=
    hasSum_sum (fun k _ => (hasSum_desc k).mul_left (c k))
  simp only [mul_one] at h
  have hfun : (fun n : ℕ => (exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n ! : ℝ)) • f n)
      = (fun n : ℕ => ∑ k ∈ Finset.range N,
        c k * (exp (-1) / (n ! : ℝ) * (n.descFactorial k : ℝ))) := by
    funext n
    rw [hf n, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [NNReal.coe_one, one_pow, mul_one]
    ring
  rw [hfun]
  exact h

theorem cast_desc (n k : ℕ) :
    (n.descFactorial (k + 1) : ℝ) = ((n : ℝ) - k) * (n.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt k n with h | h
  · push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.descFactorial_of_lt h]
    simp

theorem integral_poly (f : ℕ → ℝ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ)
    (hf : ∀ n : ℕ, f n = c0 + c1 * n + c2 * (n * (n - 1)) + c3 * (n * (n - 1) * (n - 2))
      + c4 * (n * (n - 1) * (n - 2) * (n - 3))
      + c5 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
      + c6 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5))
      + c7 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6))
      + c8 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7))) :
    ∫ n, f n ∂(poissonMeasure 1) = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 := by
  have h := integral_desc_sum f (fun k => [c0, c1, c2, c3, c4, c5, c6, c7, c8].getD k 0) 9 ?_
  · rw [h]
    simp [Finset.sum_range_succ]
  · intro n
    rw [hf n]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cast_desc, Nat.descFactorial_zero]
    simp
    ring

end OMA.P2509

open ProbabilityTheory MeasureTheory Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  -- the quartic whose root gives the fourth-moment condition
  have hq : ∃ α : ℝ, α ∈ Set.Icc (-1 / 10 : ℝ) 0 ∧
      200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1 = 0 := by
    have hc : ContinuousOn (fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1)
        (Set.Icc (-1 / 10 : ℝ) 0) := by fun_prop
    have h := intermediate_value_Icc (by norm_num : (-1 / 10 : ℝ) ≤ 0) hc
    have h0 : (0 : ℝ) ∈ Set.Icc
        ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) (-1 / 10))
        ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) 0) := by
      constructor <;> norm_num
    obtain ⟨α, hα, hα0⟩ := h h0
    exact ⟨α, hα, hα0⟩
  obtain ⟨α, ⟨hα1, hα2⟩, hα0⟩ := hq
  have hpos : (0 : ℝ) < 1 + 2 * α ^ 2 := by positivity
  set s : ℝ := (Real.sqrt (1 + 2 * α ^ 2))⁻¹ with hs
  have hspos : 0 < s := by
    rw [hs]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hs2 : s ^ 2 * (1 + 2 * α ^ 2) = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have hS : ∀ n : ℕ, OMA.S_arxiv_2509_03065.S α n
      = s * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) := fun n => rfl
  have e2 : ∫ n, OMA.S_arxiv_2509_03065.S α n ^ 2 ∂(poissonMeasure 1)
      = s ^ 2 * (1 + 2 * α ^ 2) := by
    rw [OMA.P2509.integral_poly (fun n => OMA.S_arxiv_2509_03065.S α n ^ 2)
      (s ^ 2 * (1 - 2 * α + 1 * α ^ 2))
      (s ^ 2 * (-1 + 2 * α))
      (s ^ 2 * (1 - 2 * α))
      (s ^ 2 * (2 * α))
      (s ^ 2 * (1 * α ^ 2))
      (s ^ 2 * (0))
      (s ^ 2 * (0))
      (s ^ 2 * (0))
      (s ^ 2 * (0))
      (fun n => by simp only [hS]; ring)]
    ring
  have e3 : ∫ n, OMA.S_arxiv_2509_03065.S α n ^ 3 ∂(poissonMeasure 1)
      = s ^ 3 * (1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3) := by
    rw [OMA.P2509.integral_poly (fun n => OMA.S_arxiv_2509_03065.S α n ^ 3)
      (s ^ 3 * (-1 + 3 * α - 3 * α ^ 2 + 1 * α ^ 3))
      (s ^ 3 * (1 - 3 * α + 3 * α ^ 2 - 2 * α ^ 3))
      (s ^ 3 * (1 * α ^ 3))
      (s ^ 3 * (1 + 3 * α))
      (s ^ 3 * (3 * α + 9 * α ^ 2 + 5 * α ^ 3))
      (s ^ 3 * (3 * α ^ 2 + 6 * α ^ 3))
      (s ^ 3 * (1 * α ^ 3))
      (s ^ 3 * (0))
      (s ^ 3 * (0))
      (fun n => by simp only [hS]; ring)]
    ring
  have e4 : ∫ n, OMA.S_arxiv_2509_03065.S α n ^ 4 ∂(poissonMeasure 1)
      = s ^ 4 * (4 + 24 * α + 108 * α ^ 2 + 224 * α ^ 3 + 212 * α ^ 4) := by
    rw [OMA.P2509.integral_poly (fun n => OMA.S_arxiv_2509_03065.S α n ^ 4)
      (s ^ 4 * (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + 1 * α ^ 4))
      (s ^ 4 * (-1 + 4 * α - 6 * α ^ 2 + 4 * α ^ 3))
      (s ^ 4 * (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3))
      (s ^ 4 * (2 + 8 * α + 4 * α ^ 3))
      (s ^ 4 * (1 + 16 * α + 54 * α ^ 2 + 60 * α ^ 3 + 26 * α ^ 4))
      (s ^ 4 * (4 * α + 42 * α ^ 2 + 116 * α ^ 3 + 96 * α ^ 4))
      (s ^ 4 * (6 * α ^ 2 + 44 * α ^ 3 + 72 * α ^ 4))
      (s ^ 4 * (4 * α ^ 3 + 16 * α ^ 4))
      (s ^ 4 * (1 * α ^ 4))
      (fun n => by simp only [hS]; ring)]
    ring
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [e2, hs2]
  · rw [e4]
    have h1 : (4 : ℝ) + 24 * α + 108 * α ^ 2 + 224 * α ^ 3 + 212 * α ^ 4
        = 3 * (1 + 2 * α ^ 2) ^ 2 := by linarith
    rw [h1]
    have h2 : s ^ 4 * (3 * (1 + 2 * α ^ 2) ^ 2) = 3 * (s ^ 2 * (1 + 2 * α ^ 2)) ^ 2 := by ring
    rw [h2, hs2]
    norm_num
  · rw [e3]
    have h3 : (0 : ℝ) < 1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3 := by
      have ha3 : (-1 / 1000 : ℝ) ≤ α ^ 3 := by
        have hneg : 0 ≤ -α := by linarith
        have hle : -α ≤ 1 / 10 := by linarith
        have hcube : (-α) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hneg hle 3
        have hodd : (-α) ^ 3 = -α ^ 3 := by ring
        rw [hodd] at hcube
        norm_num at hcube
        linarith
      nlinarith [sq_nonneg α]
    exact (mul_pos (pow_pos hspos 3) h3).ne'

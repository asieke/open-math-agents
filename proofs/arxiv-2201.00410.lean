import OMAStatements.S_arxiv_2201_00410

namespace OMA.Cheb220100410

open Polynomial Polynomial.Chebyshev

-- Product formula: 2 T_m U_n = U_{n+m} + U_{n-m}.
theorem two_T_mul_U (m n : ℤ) :
    2 * T ℝ m * U ℝ n = U ℝ (n + m) + U ℝ (n - m) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one =>
    have h := U_add_one ℝ n
    rw [T_one]
    linear_combination (norm := ring_nf) -h
  | add_two m ih1 ih2 =>
    have h₁ := U_add_two ℝ (n + m)
    have h₂ := U_sub_two ℝ (n - m)
    have h₃ := T_add_two ℝ m
    have e₁ : n + (m + 2) = n + m + 2 := by ring
    have e₂ : n - (m + 2) = n - m - 2 := by ring
    have e₃ : n + (m + 1) = n + m + 1 := by ring
    have e₄ : n - (m + 1) = n - m - 1 := by ring
    rw [e₃, e₄] at ih1
    rw [e₁, e₂]
    linear_combination (norm := ring_nf) 2 * U ℝ n * h₃ - h₂ - h₁ - ih2 + 2 * (X : ℝ[X]) * ih1
  | neg_add_one m ih1 ih2 =>
    have h₁ := U_sub_one ℝ (n + (-m))
    have h₂ := U_add_one ℝ (n - (-m))
    have h₃ := T_sub_one ℝ (-m)
    have e₁ : n + (-m - 1) = n + (-m) - 1 := by ring
    have e₂ : n - (-m - 1) = n - (-m) + 1 := by ring
    have e₃ : n + (-m + 1) = n + (-m) + 1 := by ring
    have e₄ : n - (-m + 1) = n - (-m) - 1 := by ring
    rw [e₃, e₄] at ih2
    rw [e₁, e₂]
    linear_combination (norm := ring_nf) 2 * U ℝ n * h₃ - h₂ - h₁ - ih2 + 2 * (X : ℝ[X]) * ih1

-- Composition formula: U_{a k - 1} = (U_{a-1} composed with T_k) * U_{k-1}.
theorem U_mul_sub_one (a : ℕ) (k : ℤ) :
    U ℝ ((a : ℤ) * k - 1) = (U ℝ ((a : ℤ) - 1)).comp (T ℝ k) * U ℝ (k - 1) := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more a ih1 ih2 =>
    have h₁ := two_T_mul_U k (((a + 1 : ℕ) : ℤ) * k - 1)
    have h₂ := congr_arg (comp · (T ℝ k)) (U_add_two ℝ ((a : ℤ) - 1))
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at h₂
    have e₁ : ((a + 1 : ℕ) : ℤ) * k - 1 + k = ((a + 2 : ℕ) : ℤ) * k - 1 := by
      push_cast; ring
    have e₂ : ((a + 1 : ℕ) : ℤ) * k - 1 - k = (a : ℤ) * k - 1 := by
      push_cast; ring
    have e₃ : (a : ℤ) - 1 + 2 = ((a + 2 : ℕ) : ℤ) - 1 := by
      push_cast; ring
    have e₄ : (a : ℤ) - 1 + 1 = ((a + 1 : ℕ) : ℤ) - 1 := by
      push_cast; ring
    rw [e₁, e₂] at h₁
    rw [e₃, e₄] at h₂
    rw [ih1] at h₁
    rw [ih2] at h₁
    linear_combination (norm := ring_nf) -h₁ - U ℝ (k - 1) * h₂

theorem U_mul_sub_one_eval (a : ℕ) (k : ℤ) (z : ℝ) :
    (U ℝ ((a : ℤ) * k - 1)).eval z =
      (U ℝ ((a : ℤ) - 1)).eval ((T ℝ k).eval z) * (U ℝ (k - 1)).eval z := by
  rw [U_mul_sub_one, eval_mul, eval_comp]

end OMA.Cheb220100410

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  constructor
  · intro h
    have h12 := h 1 2 le_rfl (by norm_num)
    rw [OMA.Cheb220100410.U_mul_sub_one_eval 1 (κ : ℤ) x,
      OMA.Cheb220100410.U_mul_sub_one_eval 2 (κ : ℤ) y,
      OMA.Cheb220100410.U_mul_sub_one_eval 1 (κ : ℤ) y,
      OMA.Cheb220100410.U_mul_sub_one_eval 2 (κ : ℤ) x] at h12
    have u0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have u1 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
    rw [u0, u1] at h12
    simp only [U_zero, U_one, eval_one, eval_mul, eval_ofNat, eval_X, one_mul] at h12
    by_contra hcon
    have hx0 : (U ℝ ((κ : ℤ) - 1)).eval x ≠ 0 := fun h0 => hcon (Or.inl h0)
    have hy0 : (U ℝ ((κ : ℤ) - 1)).eval y ≠ 0 := fun h0 => hcon (Or.inr (Or.inl h0))
    have hT : (T ℝ κ).eval x ≠ (T ℝ κ).eval y := fun h0 => hcon (Or.inr (Or.inr h0))
    have hfac : 2 * ((U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y) *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by
      linear_combination h12
    have hne : 2 * ((U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero hx0 hy0)
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact hne h1
    · exact hT (sub_eq_zero.mp h1).symm
  · rintro (h | h | h)
    · intro α β _ _
      rw [OMA.Cheb220100410.U_mul_sub_one_eval α (κ : ℤ) x,
        OMA.Cheb220100410.U_mul_sub_one_eval β (κ : ℤ) x, h]
      ring
    · intro α β _ _
      rw [OMA.Cheb220100410.U_mul_sub_one_eval α (κ : ℤ) y,
        OMA.Cheb220100410.U_mul_sub_one_eval β (κ : ℤ) y, h]
      ring
    · intro α β _ _
      rw [OMA.Cheb220100410.U_mul_sub_one_eval α (κ : ℤ) x,
        OMA.Cheb220100410.U_mul_sub_one_eval β (κ : ℤ) y,
        OMA.Cheb220100410.U_mul_sub_one_eval α (κ : ℤ) y,
        OMA.Cheb220100410.U_mul_sub_one_eval β (κ : ℤ) x, h]
      ring

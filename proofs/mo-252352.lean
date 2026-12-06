import OMAStatements.S_mo_252352

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_one, map_neg, sub_neg_eq_add]
    ring
  have hne1 : (X - C 1 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hne2 : (X - C (-1) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero (-1)
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [hfac, natDegree_mul hne1 hne2, natDegree_X_sub_C, natDegree_X_sub_C]
  have hcomp : (X ^ 2 - 1 : ℝ[X]).comp (-X) = X ^ 2 - 1 := by
    simp
  have hroots : (X ^ 2 - 1 : ℝ[X]).roots.card = (X ^ 2 - 1 : ℝ[X]).natDegree := by
    rw [hdeg, hfac, roots_mul (mul_ne_zero hne1 hne2), roots_X_sub_C, roots_X_sub_C]
    simp
  obtain ⟨q, hq, -, hp⟩ := h 1 (X ^ 2 - 1) one_pos hdeg hcomp hroots
  have hq' := eq_X_add_C_of_natDegree_le_one (le_of_eq hq)
  have hc := congrArg (fun r => r.coeff 2) hp
  set a := q.coeff 1
  set b := q.coeff 0
  have ha : a ≠ 0 := by
    intro h0
    have : q.natDegree ≤ 0 := by
      rw [hq']
      rw [h0]
      simp
    omega
  have key : (X ^ 2 - 1 : ℝ[X]) = C (b ^ 2) - C (a ^ 2) * X ^ 2 := by
    have e : q.comp (-X) = C a * (-X) + C b := by
      conv_lhs => rw [hq']
      simp
    rw [hp, e]
    conv_lhs => rw [hq']
    simp only [map_pow]
    ring
  have hc2 := congrArg (fun r => r.coeff 2) key
  simp only [coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow, coeff_one] at hc2
  norm_num at hc2
  nlinarith [sq_pos_of_ne_zero ha]

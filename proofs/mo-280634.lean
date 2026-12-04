import OMAStatements.S_mo_280634

open Polynomial OMA.S_mo_280634

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  let g : Polynomial ℚ := X * (X - 2) * (X - 3) * (X - 4)
  have hg : g.eval 1 = -6 := by
    norm_num [g, eval_mul, eval_sub]
  have h₂ : (f t).map (algebraMap ℚ ℚ) = (X - C 1) ^ 2 * (g * (X - C t)) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, f, C_1]
    dsimp [g]
    ring
  have h₃ : (f 1).map (algebraMap ℚ ℚ) = (X - C 1) ^ 3 * g := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, f, C_1]
    dsimp [g]
    ring
  have vanishes (k : ℕ) (hk : k < 2) : (derivative^[k] (f t)).eval 1 = 0 := by
    simpa only [coe_aeval_eq_eval] using
      aeval_iterate_derivative_of_lt (f t) 2 (1 : ℚ) h₂ hk
  refine ⟨vanishes 0 (by norm_num), vanishes 1 (by norm_num), ?_, ?_⟩
  · change (derivative^[2] (f t)).eval 1 = _
    rw [← coe_aeval_eq_eval, aeval_iterate_derivative_self (f t) 2 (1 : ℚ) h₂]
    norm_num [Nat.factorial, nsmul_eq_mul, eval_mul, eval_sub, hg]
    ring
  · change (derivative^[3] (f 1)).eval 1 = _
    rw [← coe_aeval_eq_eval, aeval_iterate_derivative_self (f 1) 3 (1 : ℚ) h₃]
    norm_num [Nat.factorial, nsmul_eq_mul, hg]

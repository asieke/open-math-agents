import OMAStatements.S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a initial recurrence
  have coefficients : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simpa only [Nat.centralBinom_zero, Nat.cast_one] using initial
    | succ n ih =>
      have step : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
          2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      have denominator : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [recurrence n, ih, div_mul_eq_mul_div₀]
      exact (div_eq_iff_mul_eq denominator).2 ((mul_comm _ _).trans step)
  refine ⟨coefficients, ?_⟩
  intro n
  exact ⟨(Nat.centralBinom n : ℤ), by simpa only [Int.cast_natCast] using coefficients n⟩

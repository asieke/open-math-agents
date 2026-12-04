import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have mapOne : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul] at h
    omega
  have mapPow (n : ℕ) : f (g ^ n) = (n : ℤ) * f g := by
    induction n with
    | zero => simp [mapOne]
    | succ n ih => rw [pow_succ, hf, ih, Nat.cast_succ, add_mul, one_mul]
  have productZero : (orderOf g : ℤ) * f g = 0 := by
    rw [← mapPow, pow_orderOf_eq_one, mapOne]
  have orderNonzero : (orderOf g : ℤ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (orderOf_pos g))
  exact (mul_eq_zero.mp productZero).resolve_left orderNonzero

import OMAStatements.S_mo_57310

open OMA.S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  have translate (p : ℤ × ℤ) : (a * b ^ 2) p = (p.1 - 1, p.2 - 1) := by
    simp only [pow_two, Equiv.Perm.mul_apply, a, b, Equiv.coe_fn_mk]
    congr 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    intro p
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, a, Equiv.coe_fn_mk]
    exact Prod.ext (neg_neg _) (neg_neg _)
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, b, Equiv.coe_fn_mk]
    congr 1 <;> ring
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, a, b, Equiv.coe_fn_mk]
    congr 1 <;> ring
  · intro n
    induction n with
    | zero => simp [Equiv.Perm.one_apply]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, translate]
      push_cast
      congr 1 <;> ring

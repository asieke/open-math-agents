import OMAStatements.S_mo_190770

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have h3 : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by
    decide +kernel
  have h2 : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      ∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹ := by decide +kernel
  refine ⟨?_, ?_⟩
  · intro g h ho
    have := orderOf_dvd_of_pow_eq_one (h3 g h)
    rw [ho] at this
    omega
  · intro σ
    refine ⟨?_, h2 σ⟩
    rintro ⟨g, h, rfl⟩
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with a | a <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with b | b <;> simp [a, b]

import OMAStatements.S_mo_42015

theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  intro q hq ⟨I, h1, h2⟩
  have hf : (fun u : OMA.S_mo_42015.U => (u.val.det) * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det))
      = fun _ => (1 : ℂ) * 1 := by
    funext u
    rw [mul_one, ← Matrix.det_mul]
    have : u.val * (u⁻¹).val = 1 := by
      rw [← Submonoid.coe_mul]
      simp
    rw [this, Matrix.det_one, mul_one]
  rw [hf, h1] at h2
  simp [OMA.S_mo_42015.rho] at h2
  exact hq (by
    rcases eq_or_ne q 0 with h | h
    · simp [h] at h2
    · field_simp at h2; exact h2)

import OMAStatements.S_mo_110960

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  let e (x y : ℝ) := F x y - G x y
  have he (x y : ℝ) : |e x y| ≤ δ := h x y
  have hdecomp : (F b d - F a d - F b c + F a c) - (G b d - G a d - G b c + G a c) =
      e b d + -(e a d) + -(e b c) + e a c := by
    dsimp [e]
    ring
  rw [hdecomp]
  have h₁ := abs_add_le (e b d) (-(e a d))
  have h₂ := abs_add_le (e b d + -(e a d)) (-(e b c))
  have h₃ := abs_add_le (e b d + -(e a d) + -(e b c)) (e a c)
  rw [abs_neg] at h₁ h₂
  linarith only [h₁, h₂, h₃, he b d, he a d, he b c, he a c]

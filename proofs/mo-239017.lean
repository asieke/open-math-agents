import OMAStatements.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z)
  have hcube : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
    simpa using (hasDerivAt_pow 3 z)
  have h₁ : deriv (fun w : ℂ => w - 2 * w ^ 2) z = 1 - 4 * z := by
    calc
      _ = 1 - 2 * (2 * z) := ((hasDerivAt_id' z).sub (hsq.const_mul 2)).deriv
      _ = _ := by ring
  have h₂ : deriv (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2)) z =
      -Complex.I * (1 + 4 * z) := by
    calc
      _ = -Complex.I * (1 + 2 * (2 * z)) :=
        (((hasDerivAt_id' z).add (hsq.const_mul 2)).const_mul (-Complex.I)).deriv
      _ = _ := by ring
  have h₃ : deriv (fun w : ℂ => -2 * Complex.I * w ^ 3) z = -6 * Complex.I * z ^ 2 := by
    calc
      _ = (-2 * Complex.I) * (3 * z ^ 2) := (hcube.const_mul (-2 * Complex.I)).deriv
      _ = _ := by ring
  constructor
  · simp only [h₁, h₂, h₃, mul_pow, neg_sq, Complex.I_sq]
    ring
  · norm_num

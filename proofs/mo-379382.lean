import OMAStatements.S_mo_379382

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  have discriminant_identity (r : ℂ) :
      (2 * a * r + b)^2 - 4 * a * (a * r^2 + b * r + c) = b^2 - 4 * a * c := by
    ring
  constructor
  · rintro ⟨r, hroot, hderiv⟩
    simpa [hroot, hderiv] using (discriminant_identity r).symm
  · intro hdisc
    let r : ℂ := -b / (2 * a)
    have hderiv : 2 * a * r + b = 0 := by
      dsimp [r]
      field_simp [ha]
      ring
    have hprod : 4 * a * (a * r^2 + b * r + c) = 0 := by
      simpa [hderiv, hdisc] using discriminant_identity r
    exact ⟨r, (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) ha), hderiv⟩

import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    have hre : (1 + (a : ℂ) * Complex.I).re = 1 := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    intro hzero
    rw [hzero, Complex.zero_re] at hre
    exact zero_ne_one hre
  · intro z
    constructor
    · intro h
      by_contra hz
      have hu : IsUnit (-z) := isUnit_iff_ne_zero.mpr (by simpa using hz)
      have hzero : IsUnit (0 : ℂ) := by
        simpa only [Complex.ofReal_one, one_mul, neg_add_cancel] using h 1 (-z) hu
      exact (isUnit_iff_ne_zero.mp hzero) rfl
    · rintro rfl a u hu
      simpa only [mul_zero, add_zero] using hu

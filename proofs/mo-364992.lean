import OMAStatements.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hrad : 0 < 1 - d ^ 2 / 4 := by
    have hsum : 0 < 2 + d := by linarith
    have hprod := mul_pos (sub_pos.mpr hd') hsum
    nlinarith only [hprod]
  set r := Real.sqrt (1 - d ^ 2 / 4)
  have hr : r ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hrad.le
  refine ⟨Real.sqrt_pos.2 hrad, ?_⟩
  constructor
  · rintro ⟨hfirst, hsecond⟩
    have hprod : (x - d / 2) * d = 0 := by
      nlinarith only [hfirst, hsecond]
    have hx : x = d / 2 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hd.ne')
    refine ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [hx] at hfirst
    nlinarith only [hfirst, hr]
  · rintro ⟨rfl, hy⟩
    have hy_sq : y ^ 2 = r ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hy
    constructor <;> nlinarith only [hy_sq, hr]

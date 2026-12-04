import OMAStatements.S_mo_218546

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hden : 0 < Complex.normSq (1 - z) := by
    apply Complex.normSq_pos.mpr
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, Complex.normSq_one] at hz
    exact (lt_irrefl 1) hz
  have him : (Complex.I * (1 + z) / (1 - z)).im =
      (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    rw [Complex.div_im, ← sub_div]
    apply congrArg (fun a : ℝ => a / Complex.normSq (1 - z))
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [him]
  exact div_pos (sub_pos.mpr hz) hden

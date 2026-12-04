import OMAStatements.S_mo_334521

open MeasureTheory OMA.S_mo_334521

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have translate (x : ℝ) : osc f l x = osc f 0 (x + l) := by
    unfold osc
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have phase : y * x + l * y = y * (x + l) + 0 * y := by ring
    exact congrArg (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * f y) phase
  simp_rw [translate]
  exact integral_add_right_eq_self (fun x : ℝ => ‖osc f 0 x‖) l

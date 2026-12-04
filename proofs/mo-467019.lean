import OMAStatements.S_mo_467019

open OMA.S_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have squareSmooth : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) :=
    (contDiff_id : ContDiff ℝ ⊤ (fun x : ℝ => x)).pow 2
  have firstDerivative (x : ℝ) : HasDerivAt u (2 * x * u x) x := by
    have squareDerivative : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    change HasDerivAt (fun t : ℝ => Real.exp (t ^ 2)) (2 * x * Real.exp (x ^ 2)) x
    rw [mul_comm (2 * x)]
    exact squareDerivative.exp
  have derivU : deriv u = fun x => 2 * x * u x :=
    funext fun x => (firstDerivative x).deriv
  have secondDerivative (x : ℝ) : deriv (deriv u) x = (2 + 4 * x ^ 2) * u x := by
    have linearDerivative : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
    rw [derivU]
    calc
      deriv (fun t => 2 * t * u t) x = 2 * u x + 2 * x * (2 * x * u x) :=
        (linearDerivative.fun_mul (firstDerivative x)).deriv
      _ = (2 + 4 * x ^ 2) * u x := by ring
  have laplacian (x : ℝ) : -(deriv (deriv u) x) = -(2 + 4 * x ^ 2) * u x := by
    rw [secondDerivative x]
    ring
  refine ⟨squareSmooth.exp, ?_, laplacian, ?_⟩
  · have constantTwo : ContDiff ℝ ⊤ (fun _ : ℝ => (2 : ℝ)) := contDiff_const
    have constantFour : ContDiff ℝ ⊤ (fun _ : ℝ => (4 : ℝ)) := contDiff_const
    exact (constantTwo.add (constantFour.mul squareSmooth)).neg
  · rintro ⟨c, hc⟩
    have multiplier (x : ℝ) : -(2 + 4 * x ^ 2) = c :=
      mul_right_cancel₀ (ne_of_gt (Real.exp_pos (x ^ 2))) ((laplacian x).symm.trans (hc x))
    have atZero := multiplier 0
    have atOne := multiplier 1
    norm_num at atZero atOne
    linarith

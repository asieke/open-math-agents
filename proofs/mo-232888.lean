import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hinner : (fun ε : ℝ => deriv (fun y => u y + ε * v y) x) =
      fun ε => deriv u x + ε * deriv v x := by
    funext ε
    exact (hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv
  have hleft : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 :=
    (hasDerivAt_mul_const (v x)).const_add (u x)
  have hright : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 :=
    (hasDerivAt_mul_const (deriv v x)).const_add (deriv u x)
  change deriv (fun ε : ℝ => (u x + ε * v x) *
    (fun t : ℝ => deriv (fun y => u y + t * v y) x) ε) 0 = _
  rw [hinner, add_comm (u x * deriv v x)]
  simpa only [zero_mul, add_zero] using! (hleft.mul hright).deriv

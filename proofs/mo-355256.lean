import OMAStatements.S_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hEnd : k * L = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt hL)
  have hMid : k * (L / 2) = Real.pi / 2 := by
    rw [← mul_div_assoc, hEnd]
  have hScale (x : ℝ) : HasDerivAt (fun y : ℝ => k * y) k x :=
    hasDerivAt_const_mul k
  have hu : deriv u = fun x => Real.cos (k * x) * k := by
    funext x
    exact (hScale x).sin.deriv
  have hv : deriv v = fun x => -Real.sin (k * x) * k := by
    funext x
    exact (hScale x).cos.deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, mul_zero, Real.sin_zero]
  · simp only [u, hEnd, Real.sin_pi]
  · simp only [u, hMid, Real.sin_pi_div_two]
  · simp only [hv, mul_zero, Real.sin_zero, neg_zero, zero_mul]
  · simp only [hv, hEnd, Real.sin_pi, neg_zero, zero_mul]
  · simp only [v, mul_zero, Real.cos_zero]
  · intro x
    rw [hu]
    calc
      deriv (fun y => Real.cos (k * y) * k) x = (-Real.sin (k * x) * k) * k :=
        ((hScale x).cos.mul_const k).deriv
      _ = -(k ^ 2) * u x := by
        change (-Real.sin (k * x) * k) * k = -(k ^ 2) * Real.sin (k * x)
        ring
  · intro x
    rw [hv]
    calc
      deriv (fun y => -Real.sin (k * y) * k) x = -(Real.cos (k * x) * k) * k :=
        ((hScale x).sin.neg.mul_const k).deriv
      _ = -(k ^ 2) * v x := by
        change -(Real.cos (k * x) * k) * k = -(k ^ 2) * Real.cos (k * x)
        ring

import OMAStatements.S_mo_133070

/- The counterexample is F = sin.  It is analytic, genuinely nonlinear and has an equilibrium at 0,
   so the refutation does not depend on F being constant or lacking equilibria. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133070.main) := by
  intro H
  obtain ⟨a, f, g, hl, hr, hf, hg, h⟩ := H Real.sin Real.contDiff_sin
  -- the derivative of f never vanishes, since f has a differentiable left inverse
  have hd : ∀ x : ℝ, deriv f x ≠ 0 := by
    intro x h0
    have hc : HasDerivAt (g ∘ f) (deriv g (f x) * deriv f x) x :=
      HasDerivAt.comp x (hg (f x)).hasDerivAt (hf x).hasDerivAt
    have hid : g ∘ f = id := funext hl
    rw [hid, h0, mul_zero] at hc
    exact one_ne_zero ((hasDerivAt_id x).unique hc)
  -- every zero of sin is sent by g to a zero of the linear field
  have hz : ∀ y : ℝ, Real.sin y = 0 → a * g y = 0 := by
    intro y hy
    have e := h (g y)
    rw [hr y, hy] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (hd (g y))
  have h0 := hz 0 Real.sin_zero
  have hpi := hz Real.pi Real.sin_pi
  rcases eq_or_ne a 0 with ha | ha
  · have e := h (g (Real.pi / 2))
    rw [hr (Real.pi / 2), Real.sin_pi_div_two, ha, zero_mul, mul_zero] at e
    exact one_ne_zero e
  · have x0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
    have x1 : g Real.pi = 0 := (mul_eq_zero.mp hpi).resolve_left ha
    have : Real.pi = 0 := by
      calc Real.pi = f (g Real.pi) := (hr Real.pi).symm
        _ = f (g 0) := by rw [x0, x1]
        _ = 0 := hr 0
    exact Real.pi_ne_zero this

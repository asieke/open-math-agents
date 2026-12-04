import OMAStatements.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hBoundary hProfile hVelocity hForce
  have hInitial : u 0 = p := funext hProfile
  have endpoint (x : ℝ) (hz : ∀ t, u t x = 0) :
      q x = 0 ∧ f x = -E * deriv (deriv p) x := by
    have hTrace : (fun t => u t x) = fun _ : ℝ => 0 := funext hz
    constructor
    · simpa only [hTrace, deriv_const] using (hVelocity x).symm
    · simpa only [hTrace, hInitial, deriv_const', deriv_const, mul_zero, zero_sub, neg_mul]
        using (hForce x).symm
  have hLeft := endpoint 0 (fun t => (hBoundary t).1)
  have hRight := endpoint 1 (fun t => (hBoundary t).2)
  exact ⟨hLeft.1, hRight.1, hLeft.2, hRight.2⟩

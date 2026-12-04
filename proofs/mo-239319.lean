import OMAStatements.S_mo_239319

open OMA.S_mo_239319

private theorem mo239319_g_hasDerivAt (x : ℝ) :
    HasDerivAt g (-x * g x) x := by
  have hsquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have hhalf : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have hcoef : 2 * x / 2 = x := by ring
    simpa only [hcoef] using hsquare.div_const (2 : ℝ)
  have h : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := hhalf.neg
  unfold g
  rw [mul_comm (-x)]
  exact h.exp

private theorem mo239319_second (a b x : ℝ) :
    deriv (deriv (fun t => a * g t * b)) x = (x ^ 2 - 1) * (a * g x * b) := by
  have h : deriv (fun t => a * g t * b) = fun t => a * (-t * g t) * b := by
    funext t
    exact (((mo239319_g_hasDerivAt t).const_mul a).mul_const b).deriv
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  rw [h, (((hneg.fun_mul (mo239319_g_hasDerivAt x)).const_mul a).mul_const b).deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hx := mo239319_second 1 (g y * g z) x
  simp only [one_mul, ← mul_assoc] at hx
  have hy := mo239319_second (g x) (g z) y
  have hz := mo239319_second (g x * g y) 1 z
  simp only [mul_one] at hz
  unfold F
  rw [hx, hy, hz]
  ring

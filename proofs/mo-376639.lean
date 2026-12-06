import OMAStatements.S_mo_376639

open Polynomial in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  have h1 : OMA.S_mo_376639.cartanE6.charpoly =
      (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
    rw [Matrix.charpoly]
    have : OMA.S_mo_376639.cartanE6.charmatrix =
      !![X - 2, 1, 0, 0, 0, 0;
         1, X - 2, 1, 0, 0, 0;
         0, 1, X - 2, 1, 0, 1;
         0, 0, 1, X - 2, 1, 0;
         0, 0, 0, 1, X - 2, 0;
         0, 0, 1, 0, 0, X - 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.charmatrix, OMA.S_mo_376639.cartanE6, Matrix.scalar_apply, Matrix.diagonal]
    rw [this]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  refine ⟨h1, ?_⟩
  have h2 : (OMA.S_mo_376639.cartanE6.map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.map (Int.castRingHom ℝ) OMA.S_mo_376639.cartanE6.charpoly) := by
    rw [Matrix.charpoly_map]
  rw [h2, h1]
  have a : (√(2 + √3)) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  have b : (√(2 - √3)) ^ 2 = 2 - √3 := by
    apply Real.sq_sqrt
    have : √3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have c : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : ∀ s : ℝ, (X - C (2 - s)) * (X - C (2 + s)) = (X - 2 : ℝ[X]) ^ 2 - C (s ^ 2) := by
    intro s
    simp only [map_sub, map_add, map_pow, map_ofNat]
    ring
  have e1 := key (√(2 + √3))
  have e2 := key (√(2 - √3))
  rw [a] at e1
  rw [b] at e2
  have e3 : ((X - 2 : ℝ[X]) ^ 2 - C (2 + √3)) * ((X - 2) ^ 2 - C (2 - √3)) =
      X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 := by
    have : ((X - 2 : ℝ[X]) ^ 2 - C (2 + √3)) * ((X - 2) ^ 2 - C (2 - √3)) =
        ((X - 2) ^ 2 - 2) ^ 2 - C (√3 ^ 2) := by
      simp only [map_sub, map_add, map_pow, map_ofNat]
      ring
    rw [this, c]
    simp only [map_ofNat]
    ring
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have : ∀ y : ℝ, C y = (C y : ℝ[X]) := fun _ => rfl
  calc _ = (X - 1) * (X - 3) * (((X - C (2 - √(2 + √3))) * (X - C (2 + √(2 + √3)))) *
        ((X - C (2 - √(2 - √3))) * (X - C (2 + √(2 - √3))))) := by
        rw [e1, e2, e3]
    _ = _ := by simp only [C_1, show (C 3 : ℝ[X]) = 3 from rfl]; ring

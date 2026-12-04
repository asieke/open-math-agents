import OMAStatements.S_mo_272552

namespace OMA.Mo272552

open OMA.S_mo_272552
open scoped Matrix

def dataMatrix : Mat 3 := !![5, 2, 2; 2, 7, 3; 2, 3, 14]

def inputVector : Fin 3 → ℝ := ![0, 1, 0]

def leftNumerator : Mat 3 := !![3, 0, 2; 0, 5, 0; 2, 0, 3]

def rightNumerator : Mat 3 := !![3, 1, 1; 1, 3, 1; 1, 1, 3]

@[local simp] lemma vecCons_last {α : Type} (a : α) (v : Fin 2 → α) :
    Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl

lemma posDef_of_diagonal_margins (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (!![a + d + e, d, e; d, b + d + f, f; e, f, c + e + f] : Mat 3).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    -- The diagonal margins give a positive weighted sum of squares.
    have hdiag : 0 < a * (x 0) ^ 2 + b * (x 1) ^ 2 + c * (x 2) ^ 2 := by
      have ha' : 0 ≤ a * (x 0) ^ 2 := by positivity
      have hb' : 0 ≤ b * (x 1) ^ 2 := by positivity
      have hc' : 0 ≤ c * (x 2) ^ 2 := by positivity
      by_cases h0 : x 0 = 0
      · by_cases h1 : x 1 = 0
        · have h2 : x 2 ≠ 0 := by
            intro h2
            apply hx
            funext i
            fin_cases i
            · exact h0
            · exact h1
            · exact h2
          linarith only [ha', hb', mul_pos hc (sq_pos_of_ne_zero h2)]
        · linarith only [ha', mul_pos hb (sq_pos_of_ne_zero h1), hc']
      · linarith only [mul_pos ha (sq_pos_of_ne_zero h0), hb', hc']
    have h01 : 0 ≤ d * (x 0 + x 1) ^ 2 := by positivity
    have h02 : 0 ≤ e * (x 0 + x 2) ^ 2 := by positivity
    have h12 : 0 ≤ f * (x 1 + x 2) ^ 2 := by positivity
    have hpos : 0 < a * (x 0) ^ 2 + b * (x 1) ^ 2 + c * (x 2) ^ 2 +
        d * (x 0 + x 1) ^ 2 + e * (x 0 + x 2) ^ 2 + f * (x 1 + x 2) ^ 2 := by
      linarith only [hdiag, h01, h02, h12]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination hpos

lemma dataMatrix_posDef : dataMatrix.PosDef := by
  convert posDef_of_diagonal_margins 1 2 9 2 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [dataMatrix]

lemma leftMatrix_posDef : ((1 / 5 : ℝ) • leftNumerator).PosDef := by
  have h : leftNumerator.PosDef := by
    convert posDef_of_diagonal_margins 1 5 1 0 2 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [leftNumerator]
  exact h.smul (by norm_num)

lemma rightMatrix_posDef : ((1 / 5 : ℝ) • rightNumerator).PosDef := by
  have h : rightNumerator.PosDef := by
    convert posDef_of_diagonal_margins 1 1 1 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rightNumerator]
  exact h.smul (by norm_num)

lemma leftMatrix_feasible (spd : Bool) :
    (1 / 5 : ℝ) • leftNumerator ∈ feasible dataMatrix inputVector spd := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp leftMatrix_posDef.isUnit,
    fun _ => leftMatrix_posDef, ![0, 7, 5], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [leftNumerator, Matrix.smul_apply, smul_eq_mul]
  · intro j
    fin_cases j <;> norm_num [leftNumerator, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;>
      norm_num [leftNumerator, Matrix.smul_apply, smul_eq_mul, dataMatrix, inputVector,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma rightMatrix_feasible (spd : Bool) :
    (1 / 5 : ℝ) • rightNumerator ∈ feasible dataMatrix inputVector spd := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp rightMatrix_posDef.isUnit,
    fun _ => rightMatrix_posDef, ![2 / 20, 132 / 20, 122 / 20], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rightNumerator, Matrix.smul_apply, smul_eq_mul]
  · intro j
    fin_cases j <;> norm_num [rightNumerator, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;>
      norm_num [rightNumerator, Matrix.smul_apply, smul_eq_mul, dataMatrix, inputVector,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma midpoint_infeasible (spd : Bool) :
    (1 / 2 : ℝ) • ((1 / 5 : ℝ) • leftNumerator) + (1 / 2 : ℝ) • ((1 / 5 : ℝ) • rightNumerator)
      ∉ feasible dataMatrix inputVector spd := by
  rintro ⟨_, _, _, _, y, hy, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, leftNumerator, rightNumerator, dataMatrix, inputVector] at h0 h1 h2
  -- Clear the factor of 1/10 and eliminate the last two coordinates.
  have hy0 : 210 * y 0 = -22 := by
    linear_combination 470 * h0 - 30 * h1 - 230 * h2
  linarith only [hy0, hy 0]

end OMA.Mo272552

open OMA.S_mo_272552 OMA.Mo272552 in
theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, dataMatrix, inputVector, ?_, dataMatrix_posDef, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dataMatrix]
  · intro i
    fin_cases i <;> norm_num [inputVector]
  · norm_num [inputVector, Fin.sum_univ_three, vecCons_last]
  · intro spd E _ _ C f hC heq
    have hfeas := hC.affine_image f
    rw [heq] at hfeas
    exact midpoint_infeasible spd
      (hfeas (leftMatrix_feasible spd) (rightMatrix_feasible spd)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1))

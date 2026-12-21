import OMAStatements.S_mo_26276
import Mathlib

namespace OMA.P_mo_26276

open OMA.S_mo_26276

theorem main_proof :
    ∀ a : Fin 4 → ℂ, (∀ i, (a i) ^ 5 = 1) → a 0 * a 1 * a 2 * a 3 = 1 →
      dworkQuintic a = 0 ∧
      (dworkHessian a).det ≠ 0 ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℂ, IsUnit A.det ∧
        ∀ v : Fin 4 → ℂ,
          (1 / 2 : ℂ) * (∑ i : Fin 4, ∑ j : Fin 4, v i * dworkHessian a i j * v j) =
            ∑ k : Fin 4, (A.mulVec v k) ^ 2 := by
  intro a ha hP
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨p, q, hp2, hpq, hp0, hp4⟩ :
      ∃ p q : ℂ, p ^ 2 = 25 / 2 ∧ 2 * p * q + 4 * q ^ 2 = -5 / 2 ∧ p ≠ 0 ∧ p + 4 * q ≠ 0 := by
    set t : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with htdef
    set u : ℂ := ((Real.sqrt 5 : ℝ) : ℂ) with hudef
    have ht : t ^ 2 = 2 := by
      rw [htdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hu : u ^ 2 = 5 := by
      rw [hudef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
    have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
    refine ⟨5 * t / 2, t * (u - 5) / 8, ?_, ?_, ?_, ?_⟩
    · linear_combination (25 / 4 : ℂ) * ht
    · linear_combination (5 * (u - 5) / 8 + (u - 5) ^ 2 / 16) * ht + (1 / 8 : ℂ) * hu
    · exact div_ne_zero (mul_ne_zero (by norm_num) ht0) (by norm_num)
    · have : 5 * t / 2 + 4 * (t * (u - 5) / 8) = t * u / 2 := by ring
      rw [this]; exact div_ne_zero (mul_ne_zero ht0 hu0) (by norm_num)
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k i => ((if k = i then p else 0) + q) * a i ^ 4
  have hM : ∀ i j, (1 / 2 : ℂ) * dworkHessian a i j = ∑ k, A k i * A k j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A, dworkHessian, Finset.prod_filter, Fin.prod_univ_four, Fin.sum_univ_four] <;>
      grind
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i h; have := ha i; rw [h] at this; norm_num at this
  have hA : A = (Matrix.of fun k i : Fin 4 => (if k = i then p else 0) + q) *
      Matrix.diagonal (fun i => a i ^ 4) := by
    ext k i; simp [A, Matrix.mul_diagonal]
  have hB : (Matrix.of fun k i : Fin 4 => (if k = i then p else 0) + q).det = p ^ 3 * (p + 4 * q) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have hdetA : A.det ≠ 0 := by
    rw [hA, Matrix.det_mul, hB, Matrix.det_diagonal]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) hp4) ?_
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ha0 i))
  have hMat : (1 / 2 : ℂ) • dworkHessian a = A.transpose * A := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    exact hM i j
  refine ⟨?_, ?_, A, hdetA.isUnit, ?_⟩
  · simp only [dworkQuintic]
    linear_combination h0 + h1 + h2 + h3 - 5 * hP
  · intro hH
    have := congrArg Matrix.det hMat
    rw [Matrix.det_smul, hH, Matrix.det_mul, Matrix.det_transpose] at this
    simp at this
    exact hdetA this
  · intro v
    have e : ∀ i j, v i * dworkHessian a i j * v j = 2 * (v i * ((1 / 2 : ℂ) * dworkHessian a i j) * v j) := by
      intro i j; ring
    simp_rw [e, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

end OMA.P_mo_26276

theorem OMA.solution : type_of% @OMA.S_mo_26276.main := OMA.P_mo_26276.main_proof

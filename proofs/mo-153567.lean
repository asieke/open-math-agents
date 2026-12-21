import OMAStatements.S_mo_153567
import Mathlib

open OMA.S_mo_153567 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_153567.main := by
  intro κ τ T N B hT hN hB h1 h2 h3 h4 h5 h6 s
  have key : ∀ i j : Fin 3, ∀ s, T s i * T s j + N s i * N s j + B s i * B s j =
      T 0 i * T 0 j + N 0 i * N 0 j + B 0 i * B 0 j := by
    intro i j s
    have hd : ∀ x, HasDerivAt (fun s => T s i * T s j + N s i * N s j + B s i * B s j) 0 x := by
      intro x
      have hTi := hasDerivAt_pi.1 (hT x) i
      have hTj := hasDerivAt_pi.1 (hT x) j
      have hNi := hasDerivAt_pi.1 (hN x) i
      have hNj := hasDerivAt_pi.1 (hN x) j
      have hBi := hasDerivAt_pi.1 (hB x) i
      have hBj := hasDerivAt_pi.1 (hB x) j
      refine (((hTi.mul hTj).add (hNi.mul hNj)).add (hBi.mul hBj)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_mul]
      ring
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => Matrix.of ![T s, N s, B s]
  simp only [dot3] at *
  have hM0 : F 0 * (F 0)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [F, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    · linear_combination h1
    · linear_combination h4
    · linear_combination h5
    · linear_combination h4
    · linear_combination h2
    · linear_combination h6
    · linear_combination h5
    · linear_combination h6
    · linear_combination h3
  have hMT0 : (F 0)ᵀ * F 0 = 1 := mul_eq_one_comm.mp hM0
  have hMTs : (F s)ᵀ * F s = 1 := by
    rw [← hMT0]
    ext i j
    simpa [F, Matrix.mul_apply, Fin.sum_univ_three] using key i j s
  have hFs : F s * (F s)ᵀ = 1 := mul_eq_one_comm.mp hMTs
  have e : ∀ i j, (F s * (F s)ᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [hFs]
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  simp [F, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at e00 e11 e22 e01 e02 e12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e00
  · linear_combination e11
  · linear_combination e22
  · linear_combination e01
  · linear_combination e02
  · linear_combination e12

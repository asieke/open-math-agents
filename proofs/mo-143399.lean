import OMAStatements.S_mo_143399
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let I : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![a, 0]]
  let J : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![α, t], ![-a * t, -α]]
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I, j := J, k := I * J
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hα | ring1
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  let f := B.liftHom
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ i j, f x i j = 0 := fun i j => by rw [hx]; rfl
    have e11 := e 0 0
    have e12 := e 0 1
    have e21 := e 1 0
    have e22 := e 1 1
    simp [f, B, QuaternionAlgebra.Basis.lift, I, J,
      Algebra.algebraMap_eq_smul_one] at e11 e12 e21 e22
    have h0 : x.re = 0 := by
      have : 2 * x.re = 0 := by linear_combination e11 + e22
      simpa [h2] using this
    have h1 : x.imI = 0 := by
      have : 2 * a * x.imI = 0 := by linear_combination a * e12 + e21
      simpa [h2, ha] using this
    have D1 : α * x.imJ - a * t * x.imK = 0 := by linear_combination e11 - h0
    have D2 : t * x.imJ - α * x.imK = 0 := by linear_combination e12 - h1
    have hJ : x.imJ = 0 := by
      have : b * x.imJ = 0 := by linear_combination α * D1 - a * t * D2 - x.imJ * hα
      simpa [hb] using this
    have hK : x.imK = 0 := by
      have : b * x.imK = 0 := by linear_combination t * D1 - α * D2 - x.imK * hα
      simpa [hb] using this
    ext <;> simp [h0, h1, hJ, hK]
  have hbij : Function.Bijective f := by
    refine ⟨hinj, ?_⟩
    have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (by rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp)
    exact this.mp hinj
  exact ⟨AlgEquiv.ofBijective f hbij⟩

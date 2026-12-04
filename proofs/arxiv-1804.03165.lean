import OMAStatements.S_arxiv_1804_03165

open Finset MvPolynomial OMA.S_arxiv_1804_03165
open scoped BigOperators

theorem OMA.specializedCurvature {I : Type*} [Fintype I]
    (a b : Equiv.Perm I) (n : ℕ) :
    specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
  calc
    _ = ∑ i : I, ((X (a i) : MvPolynomial I ℚ) ^ n - X (b i) ^ n) := by
      simp only [map_sum, map_mul, map_sub, specialize, eval₂Hom_X',
        Sum.elim_inl, Sum.elim_inr]
      apply Finset.sum_congr rfl
      intro i _
      exact (Commute.all (X (a i)) (X (b i))).mul_geom_sum₂ n
    _ = 0 := by
      rw [Finset.sum_sub_distrib,
        Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n),
        Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n), sub_self]

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  rw [← Matrix.map_mul (f := specialize a b n), curvature, Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero (specialize a b n)), OMA.specializedCurvature,
    Matrix.diagonal_zero]

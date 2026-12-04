import OMAStatements.S_mo_406533

lemma OMA.det_sub_single_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P : Matrix ι ι R) (a : ι) (s : R) :
    (P - Matrix.single a a s).det = P.det - s * P.adjugate a a := by
  have hrow : P - Matrix.single a a s = P.updateRow a (P a + (-s) • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [Matrix.sub_apply, sub_eq_add_neg]
      · simp [Matrix.sub_apply, Matrix.single_apply_of_col_ne _ _ (Ne.symm hj), hj]
    · simp [Matrix.sub_apply, Matrix.single_apply_of_row_ne (Ne.symm hi), hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    ← Matrix.adjugate_apply, neg_mul, ← sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z L P D
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← sub_sub]
  change (P - Matrix.single a a s).det = 0 ↔ P.det - s * P.adjugate a a = 0
  rw [OMA.det_sub_single_diagonal]

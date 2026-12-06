import OMAStatements.S_mo_230836

lemma OMA.map_mul_aux {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) R) :
    (a * b).map D = a.map D * b + a * b.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  constructor
  · unfold OMA.S_mo_230836.act
    have h0 : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    simp [h0]
  · intro g h
    unfold OMA.S_mo_230836.act
    have e1 : ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        (g : Matrix (Fin n) (Fin n) R) * h := by simp
    have e2 : (((g * h)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by simp
    have hh : (h : Matrix (Fin n) (Fin n) R) *
        ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul]; simp
    rw [e1, e2, OMA.map_mul_aux]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hh2 : (h : Matrix (Fin n) (Fin n) R) *
        (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
        ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    rw [hh2]
    abel

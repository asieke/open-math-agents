import OMAStatements.S_mo_370501

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  have hU : (1 + PowerSeries.X ^ 2 * OMA.S_mo_370501.tail γ : PowerSeries ℝ) *
      (1 + PowerSeries.X ^ 2 * OMA.S_mo_370501.tail γ : PowerSeries ℝ)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have hU0 : PowerSeries.coeff 0 (1 + PowerSeries.X ^ 2 * OMA.S_mo_370501.tail γ : PowerSeries ℝ)⁻¹ = 1 := by
    simp
  have hU1 : PowerSeries.coeff 1 (1 + PowerSeries.X ^ 2 * OMA.S_mo_370501.tail γ : PowerSeries ℝ)⁻¹ = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hU
    rw [add_mul, one_mul, mul_assoc, map_add] at h
    have h2 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℝ) ^ 2 * (OMA.S_mo_370501.tail γ *
        (1 + PowerSeries.X ^ 2 * OMA.S_mo_370501.tail γ : PowerSeries ℝ)⁻¹)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp
    rw [h2, add_zero] at h
    simpa using h
  have hR0 : (OMA.S_mo_370501.reciprocalExpansion γ).constantCoeff = 0 := by
    simp [OMA.S_mo_370501.reciprocalExpansion]
  have hR1 : PowerSeries.coeff 1 (OMA.S_mo_370501.reciprocalExpansion γ) = 1 := by
    unfold OMA.S_mo_370501.reciprocalExpansion
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul]
    exact hU0
  have hR2 : PowerSeries.coeff 2 (OMA.S_mo_370501.reciprocalExpansion γ) = 0 := by
    unfold OMA.S_mo_370501.reciprocalExpansion
    rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul]
    exact hU1
  have inst : Invertible (PowerSeries.coeff 1 (OMA.S_mo_370501.reciprocalExpansion γ)) :=
    invertibleOfNonzero (by rw [hR1]; exact one_ne_zero)
  have hinv : ⅟(PowerSeries.coeff 1 (OMA.S_mo_370501.reciprocalExpansion γ)) = 1 :=
    invOf_eq_right_inv (by rw [hR1, mul_one])
  have hrec : ∀ n : ℕ, PowerSeries.coeff (n + 2) (OMA.S_mo_370501.reciprocalExpansion γ).substInv =
      -PowerSeries.coeff (n + 2) ((OMA.S_mo_370501.reciprocalExpansion γ).subst
        (∑ i : Fin (n + 2), PowerSeries.C (PowerSeries.coeff i.val
          (OMA.S_mo_370501.reciprocalExpansion γ).substInv) * PowerSeries.X ^ i.val)) := by
    intro n
    simp only [PowerSeries.substInv, PowerSeries.coeff_mk]
    rw [PowerSeries.substInvFun, hinv]
    · simp
    · intro h
      exact absurd h (Nat.succ_ne_zero n)
  have hQ0 : PowerSeries.coeff 0 (OMA.S_mo_370501.reciprocalExpansion γ).substInv = 0 := by
    simp [PowerSeries.substInv, PowerSeries.substInvFun]
  have hQ1 : PowerSeries.coeff 1 (OMA.S_mo_370501.reciprocalExpansion γ).substInv = 1 := by
    rw [PowerSeries.coeff_one_substInv, hinv]
  refine ⟨(OMA.S_mo_370501.reciprocalExpansion γ).substInv,
    PowerSeries.subst_substInv_right _ hR0, PowerSeries.subst_substInv_left _ hR0,
    hQ0, hQ1, ?_, hrec⟩
  have h2 : PowerSeries.coeff 2 (OMA.S_mo_370501.reciprocalExpansion γ).substInv =
      -PowerSeries.coeff 2 ((OMA.S_mo_370501.reciprocalExpansion γ).subst
        (∑ i : Fin 2, PowerSeries.C (PowerSeries.coeff i.val
          (OMA.S_mo_370501.reciprocalExpansion γ).substInv) * PowerSeries.X ^ i.val)) := hrec 0
  rw [h2]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hQ0, hQ1, map_zero, zero_mul, zero_add,
    map_one, one_mul, pow_one]
  rw [PowerSeries.X_subst, hR2, neg_zero]

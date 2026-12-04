import OMAStatements.S_mo_198082

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X inst f mf dr S pick step best O k hk hc
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_one : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hc_real : (O.card : ℝ) ≤ k := by exact_mod_cast hc
  have gain_bound (i : ℕ) :
      f O - f (S i) ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) := by
    have gain_nonneg : 0 ≤ f (S (i + 1)) - f (S i) := by
      apply sub_nonneg.mpr
      apply mf
      rw [step i]
      exact Finset.subset_insert _ _
    have union_bound (T : Finset X) :
        f (T ∪ S i) - f (S i) ≤ (T.card : ℝ) * (f (S (i + 1)) - f (S i)) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        have marginal_bound :
            f (insert x (T ∪ S i)) - f (T ∪ S i) ≤ f (S (i + 1)) - f (S i) := by
          by_cases hmem : x ∈ T ∪ S i
          · simpa only [Finset.insert_eq_of_mem hmem, sub_self] using gain_nonneg
          · exact (dr (S i) (T ∪ S i) Finset.subset_union_right x hmem).trans (best i x)
        rw [Finset.insert_union, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        linarith only [ih, marginal_bound]
    calc
      f O - f (S i) ≤ f (O ∪ S i) - f (S i) :=
        sub_le_sub_right (mf Finset.subset_union_left) _
      _ ≤ (O.card : ℝ) * (f (S (i + 1)) - f (S i)) := union_bound O
      _ ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) :=
        mul_le_mul_of_nonneg_right hc_real gain_nonneg
  have factor_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hk_pos).2 (by simpa only [one_mul] using hk_one))
  have gap_step (i : ℕ) :
      f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := by
    have divided : (f O - f (S i)) / (k : ℝ) ≤ f (S (i + 1)) - f (S i) :=
      (div_le_iff₀ hk_pos).2 (by simpa only [mul_comm] using gain_bound i)
    rw [sub_mul, one_mul, div_mul_eq_mul_div₀, one_mul]
    linarith only [divided]
  have gap_bound (i : ℕ) :
      f O - f (S i) ≤ (1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := gap_step i
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0))) :=
          mul_le_mul_of_nonneg_left ih factor_nonneg
        _ = _ := by rw [pow_succ', mul_assoc]
  refine ⟨gap_bound, ?_⟩
  intro hzero
  have bound_at_k := gap_bound k
  rw [hzero, sub_zero] at bound_at_k
  rw [sub_mul, one_mul]
  linarith only [bound_at_k]

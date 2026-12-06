import OMAStatements.S_arxiv_2304_13823

namespace OMA.Sol_2304_13823

open OMA.S_arxiv_2304_13823 Finset

lemma val_eq_pred_succ {n : ℕ} (x : Fin (n + 2)) (hx : x ≠ 0) :
    x.val = (x - 1).val + 1 := by
  rw [Fin.coe_sub_one, if_neg hx]
  have : x.val ≠ 0 := fun h => hx (Fin.ext h)
  omega

lemma loop_mul {n : ℕ} (b : Fin (n + 2) → ℚ)
    (hD : ∏ t, b t + (-1) ^ (n + 2 - 1) ≠ 0) :
    Aloop (n + 2) b * Mloop (n + 2) b = 1 := by
  ext i j
  have hne : i ≠ i + 1 := by
    intro h
    have h0 : (1 : Fin (n + 2)) = 0 := by
      have := congrArg (fun x => x - i) h
      simpa using this.symm
    exact one_ne_zero h0
  have hF3 : ∀ j : Fin (n + 2), j + 1 + Fin.ofNat (n + 2) ((i - 1 - j).val) = i := by
    intro j
    rw [Fin.ofNat_val_eq_self]; abel
  rw [Matrix.mul_apply, Fintype.sum_eq_add i (i + 1) hne]
  · have hA1 : Aloop (n + 2) b i i = b i := by simp [Aloop]
    have hA2 : Aloop (n + 2) b i (i + 1) = 1 := by simp [Aloop, hne.symm]
    rw [hA1, hA2, one_mul]
    by_cases hij : i = j
    · subst hij
      have g1 : (i - i).val = 0 := by simp
      have g2 : (i - 1 - i).val = n + 1 := by
        have : i - 1 - i = -1 := by abel
        rw [this, Fin.coe_neg_one]
      have g3 : (i - (i + 1)).val = n + 1 := by
        have : i - (i + 1) = -1 := by abel
        rw [this, Fin.coe_neg_one]
      have g4 : (i + 1 - 1 - i).val = 0 := by simp
      have g5 : b i * ∏ t ∈ range (n + 1), b (i + 1 + Fin.ofNat (n + 2) t) = ∏ t, b t := by
        have e1 : ∏ t, b t = ∏ t : Fin (n + 2), b (i + 1 + t) :=
          (Equiv.prod_comp (Equiv.addLeft (i + 1)) b).symm
        have e2 : ∏ t : Fin (n + 2), b (i + 1 + t)
            = ∏ t ∈ range (n + 2), b (i + 1 + Fin.ofNat (n + 2) t) := by
          rw [← Fin.prod_univ_eq_prod_range (fun t => b (i + 1 + Fin.ofNat (n + 2) t)) (n + 2)]
          simp
        have e3 := hF3 i
        rw [g2] at e3
        rw [e1, e2, prod_range_succ _ (n + 1), e3, mul_comm]
      rw [Matrix.one_apply_eq]
      unfold Mloop
      rw [g1, g2, g3, g4]
      simp only [pow_zero, prod_range_zero, one_mul, mul_one]
      rw [← mul_div_assoc, g5, ← add_div]
      exact div_self hD
    · have f1 : (i + 1 - 1 - j).val = (i - 1 - j).val + 1 := by
        have h1 : i + 1 - 1 - j = i - j := by abel
        have h2 : i - 1 - j = i - j - 1 := by abel
        rw [h1, h2]
        exact val_eq_pred_succ _ (sub_ne_zero.mpr hij)
      have f2 : (j - i).val = (j - (i + 1)).val + 1 := by
        have h2 : j - (i + 1) = j - i - 1 := by abel
        rw [h2]
        exact val_eq_pred_succ _ (sub_ne_zero.mpr (Ne.symm hij))
      rw [Matrix.one_apply_ne hij]
      unfold Mloop
      rw [f1, f2, prod_range_succ, hF3]
      ring
  · rintro x ⟨h1, h2⟩
    simp [Aloop, h1, h2]

lemma chain_mul (k : ℕ) (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain k b * Mchain k b = 1 := by
  have hP : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hb t)
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hlt : i.val < j.val := hij
    have hk : i.val + 1 < k := by have := j.isLt; omega
    have hne : i ≠ (⟨i.val + 1, hk⟩ : Fin k) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Fintype.sum_eq_add i ⟨i.val + 1, hk⟩ hne]
    · have hA1 : Achain k b i i = b i := by simp [Achain]
      have hA2 : Achain k b i ⟨i.val + 1, hk⟩ = 1 := by simp [Achain, hne.symm]
      rw [hA1, hA2, one_mul, Matrix.one_apply_ne hij.ne]
      have hle1 : i ≤ j := hij.le
      have hle2 : (⟨i.val + 1, hk⟩ : Fin k) ≤ j := by
        rw [Fin.le_def]; exact hlt
      simp only [Mchain, if_pos hle1, if_pos hle2]
      have hset : (univ.filter (fun t : Fin k => t < (⟨i.val + 1, hk⟩ : Fin k) ∨ j < t))
          = insert i (univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]
        omega
      have hnotin : i ∉ univ.filter (fun t : Fin k => t < i ∨ j < t) := by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
        omega
      rw [hset, prod_insert hnotin]
      have hpow : (j : ℕ) - i = ((j : ℕ) - (i.val + 1)) + 1 := by omega
      rw [hpow]
      ring
    · rintro x ⟨h1, h2⟩
      have h3 : (x : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext h)
      simp [Achain, h1, h3]
  · subst hij
    rw [Finset.sum_eq_single i]
    · have hset : univ.filter (fun t : Fin k => t < i ∨ i < t) = univ.erase i := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, Fin.lt_def]
        omega
      have hA1 : Achain k b i i = b i := by simp [Achain]
      rw [hA1, Matrix.one_apply_eq]
      simp only [Mchain, le_refl, if_true, Nat.sub_self, pow_zero, one_mul]
      rw [hset, ← mul_div_assoc, Finset.mul_prod_erase _ _ (mem_univ i)]
      exact div_self hP
    · intro l _ hl
      by_cases h : (l : ℕ) = i + 1
      · have h' : ¬ l ≤ i := by rw [Fin.le_def]; omega
        simp [Mchain, h']
      · simp [Achain, hl, h]
    · simp
  · have hlt : j.val < i.val := hij
    rw [Matrix.one_apply_ne hij.ne']
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : l = i
    · subst h1
      simp [Mchain, not_le.mpr hij]
    · by_cases h2 : (l : ℕ) = i + 1
      · have h' : ¬ l ≤ j := by rw [Fin.le_def]; omega
        simp [Mchain, h']
      · simp [Achain, h1, h2]

end OMA.Sol_2304_13823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k inst hk b
  refine ⟨fun hD => ?_, fun hb => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact Matrix.inv_eq_right_inv (OMA.Sol_2304_13823.loop_mul b hD)
  · exact Matrix.inv_eq_right_inv (OMA.Sol_2304_13823.chain_mul k b hb)

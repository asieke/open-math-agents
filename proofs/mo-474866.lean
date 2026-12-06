import OMAStatements.S_mo_474866

open OMA.S_mo_474866 Matrix
open scoped Matrix.Norms.Operator

namespace OMA.S_mo_474866

def scaleC {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.property i j]⟩

def zeroC {n : ℕ} : Coeff n := ⟨0, fun i j => by simp⟩

lemma lower_scaleC {n : ℕ} (c : ℝ) (a : Coeff n) : lower (scaleC c a) = c • lower a := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [lower, scaleC, fromBlocks]

lemma upper_scaleC {n : ℕ} (c : ℝ) (a : Coeff n) : upper (scaleC c a) = c • upper a := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [upper, scaleC, fromBlocks]

lemma lower_zero' {n : ℕ} : lower (zeroC : Coeff n) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [lower, zeroC, fromBlocks]

lemma upper_zero' {n : ℕ} : upper (zeroC : Coeff n) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [upper, zeroC, fromBlocks]

lemma word_append {n : ℕ} (h : ℝ) (K1 K2 : List (Pair n)) :
    word h (K1 ++ K2) = word h K1 * word h K2 := by
  simp [word, List.prod_append]

lemma word_replicate {n : ℕ} (h : ℝ) (N : ℕ) (p : Pair n) :
    word h (List.replicate N p) =
      (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) ^ N := by
  simp [word, List.map_replicate, List.prod_replicate]

lemma exp_scale_pow {n : ℕ} (h : ℝ) (N : ℕ) (hN : N ≠ 0) (X : Big n) :
    NormedSpace.exp (h • ((1 / (N : ℝ)) • X)) ^ N = NormedSpace.exp (h • X) := by
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm, smul_smul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [smul_smul, mul_assoc, mul_one_div_cancel this, mul_one]

lemma pair_refine {n : ℕ} (h : ℝ) (p : Pair n) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : List (Pair n),
      word h K = NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖lower p.1‖ + ‖upper p.2‖) / ε)
  have hN0 : N ≠ 0 := by
    rintro rfl
    have : 0 ≤ (‖lower p.1‖ + ‖upper p.2‖) / ε := by positivity
    simp at hN
    linarith
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Nat.pos_of_ne_zero hN0
    exact_mod_cast this
  have hb : (‖lower p.1‖ + ‖upper p.2‖) / N < ε := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN
    linarith
  have hl : ‖lower p.1‖ / N < ε := by
    refine lt_of_le_of_lt ?_ hb
    gcongr
    linarith [norm_nonneg (upper p.2)]
  have hu : ‖upper p.2‖ / N < ε := by
    refine lt_of_le_of_lt ?_ hb
    gcongr
    linarith [norm_nonneg (lower p.1)]
  refine ⟨List.replicate N (scaleC (1 / (N : ℝ)) p.1, zeroC) ++
      List.replicate N (zeroC, scaleC (1 / (N : ℝ)) p.2), ?_, ?_⟩
  · rw [word_append, word_replicate, word_replicate]
    simp only [lower_scaleC, upper_scaleC, lower_zero', upper_zero', smul_zero,
      NormedSpace.exp_zero, mul_one, one_mul]
    rw [exp_scale_pow h N hN0, exp_scale_pow h N hN0]
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · rw [List.eq_of_mem_replicate hq]
      simp only [lower_scaleC, upper_zero', norm_zero, norm_smul, Real.norm_eq_abs]
      refine ⟨?_, hε⟩
      rw [abs_of_pos (by positivity)]
      simpa [div_eq_inv_mul] using hl
    · rw [List.eq_of_mem_replicate hq]
      simp only [upper_scaleC, lower_zero', norm_zero, norm_smul, Real.norm_eq_abs]
      refine ⟨hε, ?_⟩
      rw [abs_of_pos (by positivity)]
      simpa [div_eq_inv_mul] using hu

lemma list_refine {n : ℕ} (h : ℝ) (ε : ℝ) (hε : 0 < ε) (L : List (Pair n)) :
    ∃ K : List (Pair n), word h K = word h L ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p L ih =>
    obtain ⟨K1, h1, s1⟩ := pair_refine h p ε hε
    obtain ⟨K2, h2, s2⟩ := ih
    refine ⟨K1 ++ K2, ?_, ?_⟩
    · have : word h (p :: L) = (NormedSpace.exp (h • lower p.1) *
          NormedSpace.exp (h • upper p.2)) * word h L := by simp [word]
      rw [this, word_append, h1, h2]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact s1 q hq
      · exact s2 q hq

end OMA.S_mo_474866

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  obtain ⟨K, hK, hs⟩ := OMA.S_mo_474866.list_refine h ε hε L
  exact ⟨K, hK.trans hf, hs⟩

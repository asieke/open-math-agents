import OMAStatements.S_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    intro x
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    refine h2.congr_deriv ?_
    norm_num
  have hbdd : ∃ m : ℝ, ∀ x : ℝ, m ≤ x ^ 2 / 2 :=
    ⟨0, fun x => by positivity⟩
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |x - y| ≤ L * |x - y| :=
    ⟨1, zero_le_one, fun x y => by rw [one_mul]⟩
  have hW : OMA.S_mo_22687.StrongWolfe (fun y : ℝ => y ^ 2 / 2) (fun y : ℝ => y)
      (1 / 10) (1 / 2) 1 (-1) (3 / 5) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num [abs_of_nonneg, abs_of_nonpos]
  have key := h (fun y : ℝ => y ^ 2 / 2) (fun y : ℝ => y) hderiv hbdd hlip
    (1 / 10) (1 / 2) 1 (3 / 5) (by norm_num) (by norm_num) (by norm_num)
    one_ne_zero hW (-1)
  dsimp only at key
  rcases key with h0 | ⟨a, ⟨ha, harmijo, _⟩, _⟩
  · norm_num at h0
  · nlinarith [ha, harmijo, sq_nonneg a]

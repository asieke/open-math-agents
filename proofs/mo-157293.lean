import OMAStatements.S_mo_157293

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hmul
    have hinv : ∀ x, q x * q (-x) = 1 := by
      intro x
      rw [← hmul, add_neg_cancel, h0]
    have hne : ∀ x, q x ≠ 0 := by
      intro x hx
      have h := hinv x
      rw [hx, zero_mul] at h
      exact zero_ne_one h
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := by
      intro f hf hfc
      apply Continuous.integrable_of_hasCompactSupport
      · exact hf.mul (hq.comp continuous_neg)
      · exact hfc.mul_right
    refine ⟨hne, hint, ?_, ?_⟩
    · intro f g hf hfc hg hgc a b
      unfold OMA.S_mo_157293.laplace
      have h1 := hint f hf hfc
      have h2 := hint g hg hgc
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1.const_mul a) (h2.const_mul b)]
      congr 1
      ext x
      simp only [add_mul, mul_assoc]
    · intro hnorm f
      unfold OMA.S_mo_157293.laplace
      congr 1
      ext x
      congr 1
      have h1 := hinv x
      have h2 : q x * star (q x) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        simp
      exact mul_left_cancel₀ (hne x) (h1.trans h2.symm)
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_157293.weight
      fun_prop
    · simp [OMA.S_mo_157293.weight]
    · intro x y
      simp only [OMA.S_mo_157293.weight]
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Complex.ofReal_add, mul_add]
    · intro f
      unfold OMA.S_mo_157293.laplace
      congr 1
      ext x
      congr 2
      simp only [OMA.S_mo_157293.weight]
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg]
  · intro s f
    unfold OMA.S_mo_157293.laplace
    congr 1
    ext x
    simp only [Complex.ofReal_neg, mul_neg]

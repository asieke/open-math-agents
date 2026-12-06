import OMAStatements.S_mo_236504
import Mathlib

lemma oma_eval_aeval (P : MvPolynomial (Fin 2) ℝ) (a b : Polynomial ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval ![a, b] P) =
      MvPolynomial.eval ![Polynomial.eval t a, Polynomial.eval t b] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  have key : ∀ P : MvPolynomial (Fin 2) ℝ,
      (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) → P = 0 := by
    intro P hP
    have h1 : ∀ t y : ℝ, y ∈ Set.range Real.cos → MvPolynomial.eval ![t, y] P = 0 := by
      rintro t y ⟨x0, rfl⟩
      have hz : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℝ), Polynomial.C (Real.cos x0)] P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        have hsub : Set.range (fun k : ℕ => x0 + 2 * Real.pi * k) ⊆
            {t | (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℝ), Polynomial.C (Real.cos x0)] P).IsRoot t} := by
          rintro _ ⟨k, rfl⟩
          show Polynomial.eval _ _ = 0
          rw [oma_eval_aeval]
          have : Real.cos (x0 + 2 * Real.pi * k) = Real.cos x0 := by
            have := Real.cos_add_nat_mul_two_pi x0 k
            rw [show x0 + 2 * Real.pi * k = x0 + k * (2 * Real.pi) by ring]
            exact this
          have h := hP (x0 + 2 * Real.pi * k)
          rw [this] at h
          simpa using h
        refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
        intro a b hab
        have : (a : ℝ) = b := by
          have h2 : 2 * Real.pi * (a : ℝ) = 2 * Real.pi * b := by linarith [hab]
          have hp : (2 * Real.pi) ≠ 0 := by positivity
          exact mul_left_cancel₀ hp h2
        exact_mod_cast this
      have := congrArg (Polynomial.eval t) hz
      rw [oma_eval_aeval] at this
      simpa using this
    have h2 : ∀ t y : ℝ, MvPolynomial.eval ![t, y] P = 0 := by
      intro t y
      have hz : MvPolynomial.aeval ![(Polynomial.C t : Polynomial ℝ), Polynomial.X] P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        have hsub : Set.Icc (-1 : ℝ) 1 ⊆
            {y | (MvPolynomial.aeval ![(Polynomial.C t : Polynomial ℝ), Polynomial.X] P).IsRoot y} := by
          intro y hy
          show Polynomial.eval _ _ = 0
          rw [oma_eval_aeval]
          simp only [Polynomial.eval_C, Polynomial.eval_X]
          exact h1 t y ⟨Real.arccos y, Real.cos_arccos hy.1 hy.2⟩
        exact Set.Infinite.mono hsub (Set.Icc_infinite (by norm_num))
      have := congrArg (Polynomial.eval y) hz
      rw [oma_eval_aeval] at this
      simpa using this
    apply MvPolynomial.funext
    intro x
    have hx : x = ![x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    rw [hx]
    simpa using h2 (x 0) (x 1)
  refine ⟨key, ?_⟩
  rintro ⟨P, hP⟩
  have h0 : P = 0 := key P (fun x => (hP x _).2 rfl)
  have := (hP 0 0).1 (by simp [h0])
  simp at this

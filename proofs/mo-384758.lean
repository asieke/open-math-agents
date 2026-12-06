import OMAStatements.S_mo_384758
import Mathlib

open OMA.S_mo_384758

lemma oma_eval_aeval (x : Fin 2 → Polynomial ℂ) (f : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    Polynomial.eval t (MvPolynomial.aeval x f) = MvPolynomial.eval (fun i => (x i).eval t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma oma_zero_mem (S : Set (Fin 2 → ℂ)) (x : Fin 2 → Polynomial ℂ)
    (hx : ∀ t : ℂ, t ≠ 0 → (fun i => (x i).eval t) ∈ S) (h0 : (fun i => (x i).eval 0) = 0) :
    (0 : Fin 2 → ℂ) ∈ zcl S := by
  intro f hf
  have hg : MvPolynomial.aeval x f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {t : ℂ | t ≠ 0})
    · intro t ht
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, oma_eval_aeval]
      exact hf _ (hx t ht)
    · exact (Set.finite_singleton (0:ℂ)).infinite_compl
  have := oma_eval_aeval x f 0
  rw [hg, h0] at this
  simpa using this.symm

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have h1 : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) := by
    constructor
    · apply oma_zero_mem _ ![0, Polynomial.X]
      · intro t ht
        simp [Z₁, Y, ht]
      · funext i; fin_cases i <;> simp
    · apply oma_zero_mem _ ![Polynomial.X, Polynomial.X]
      · intro t ht
        simp [Z₂, Y, ht]
      · funext i; fin_cases i <;> simp
  rw [h] at h1
  have := h1 1 (by
    rintro s ⟨⟨hs1, hs2⟩, hs3⟩
    exact absurd (hs2 ▸ hs1 : s 1 = 0) hs3)
  simp at this

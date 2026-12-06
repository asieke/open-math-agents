import OMAStatements.S_mo_344563

namespace OMA.S_mo_344563
open Polynomial

lemma pow_mem_aux (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A) (h3 : (X : P)^3 ∈ A) :
    ∀ n : ℕ, n ≠ 1 → (X : P)^n ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0; simpa using A.one_mem
    by_cases h2' : n = 2
    · subst h2'; exact h2
    by_cases h3' : n = 3
    · subst h3'; exact h3
    have : n ≥ 4 := by omega
    have e : (X : P)^n = X^2 * X^(n-2) := by rw [← pow_add]; congr 1; omega
    rw [e]
    exact A.mul_mem h2 (ih (n-2) (by omega) (by omega))

lemma mem_of_coeff (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A) (h3 : (X : P)^3 ∈ A)
    (p : P) (hp : p.coeff 1 = 0) : p ∈ A := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine A.sum_mem fun n hn => ?_
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact (mem_support_iff.mp hn) hp
  have : (C (p.coeff n) * X^n : P) = p.coeff n • (X^n) := by simp [smul_eq_C_mul]
  rw [this]
  exact A.smul_mem (pow_mem_aux A h2 h3 n hn1) _

lemma normalized_of (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A) (h3 : (X : P)^3 ∈ A) :
    normalized A := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hX : IsIntegral A (X : P) := by
      refine ⟨Polynomial.X^2 - C (⟨X^2, h2⟩ : A), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp [eval₂_sub]
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      refine IsIntegral.mul ?_ (hX.pow n)
      exact (isIntegral_algebraMap (R := A) (x := (⟨C c, A.algebraMap_mem c⟩ : A)))
  · intro p
    refine ⟨X^2, h2, pow_ne_zero _ X_ne_zero, mem_of_coeff A h2 h3 _ ?_⟩
    rw [coeff_X_pow_mul']
    simp

lemma arc_aux : arc X (X^3) (X^2) := by
  simp only [arc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring
  · simp
  · simp
  · simp
  · simp only [Polynomial.coe_X]; exact PowerSeries.X_ne_zero

lemma arc_aux2 : arc (X^2) (X^4) (X^3) := by
  simp only [arc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring
  · simp
  · simp
  · simp
  · simp only [Polynomial.coe_pow, Polynomial.coe_X]; exact pow_ne_zero _ PowerSeries.X_ne_zero

lemma ring1 : imageRing X (X^3) (X^2) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hX : (X : P) ∈ imageRing X (X^3) (X^2) := Algebra.subset_adjoin (by simp)
  rw [p.as_sum_support_C_mul_X_pow]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  have : (C (p.coeff n) * X^n : P) = p.coeff n • (X^n) := by simp [smul_eq_C_mul]
  rw [this]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hX n) _

lemma ring2_eq : (imageRing (X^2) (X^4) (X^3)).toSubmodule = LinearMap.ker (Polynomial.lcoeff ℂ 1) := by
  have key : ∀ q ∈ imageRing (X^2) (X^4) (X^3), q.coeff 1 = 0 := by
    intro q hq
    unfold imageRing at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [coeff_X_pow]
    | algebraMap r => simp [← C_eq_algebraMap, coeff_C]
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [coeff_mul, Finset.Nat.antidiagonal_succ, ha, hb]
  ext p
  constructor
  · intro hp
    simp only [LinearMap.mem_ker, lcoeff_apply]
    exact key p hp
  · intro hp
    simp only [LinearMap.mem_ker, lcoeff_apply] at hp
    refine mem_of_coeff _ ?_ ?_ p hp
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)

lemma delta1 : delta (imageRing X (X^3) (X^2)) = 0 := by
  unfold delta
  rw [ring1, Algebra.top_toSubmodule]
  exact Module.finrank_zero_of_subsingleton

lemma delta2 : delta (imageRing (X^2) (X^4) (X^3)) = 1 := by
  unfold delta
  rw [ring2_eq]
  have hf : Function.Surjective (Polynomial.lcoeff ℂ 1 : P →ₗ[ℂ] ℂ) := by
    intro c
    exact ⟨C c * X, by simp [coeff_C_mul]⟩
  rw [(LinearMap.quotKerEquivOfSurjective _ hf).finrank_eq]
  exact Module.finrank_self ℂ

end OMA.S_mo_344563

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  open OMA.S_mo_344563 Polynomial in
  refine ⟨X, X^3, X^2, X^2, X^4, X^3, arc_aux, arc_aux2, ?_, ?_, delta1, delta2⟩
  · exact normalized_of _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  · exact normalized_of _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))

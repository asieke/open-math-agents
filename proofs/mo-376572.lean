import OMAStatements.S_mo_376572
import Mathlib

namespace OMA.S_mo_376572.Pf
open Matrix Module OMA.S_mo_376572 ComplexOrder

variable {n k : ℕ}

lemma jac_eq (C : Charts n k) (ε : ℝ) (p : Fin C.count) :
    jac C ε p = ε ^ k * (-1) ^ (morseIndex C p) := by
  unfold jac
  rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sign_eq (C : Charts n k) (ε : ℝ) (hε : 0 < ε) (p : Fin C.count) :
    (if 0 < jac C ε p then (1:ℤ) else if jac C ε p < 0 then -1 else 0) =
      if Even (morseIndex C p) then 1 else -1 := by
  rw [jac_eq]
  have hk : 0 < ε ^ k := pow_pos hε k
  rcases Nat.even_or_odd (morseIndex C p) with h | h
  · rw [h.neg_one_pow, mul_one, if_pos hk, if_pos h]
  · rw [h.neg_one_pow, if_neg (by linarith), if_pos (by linarith),
      if_neg (Nat.not_even_iff_odd.mpr h)]

lemma inter_eq (C : Charts n k) (ε : ℝ) (hε : 0 < ε) :
    intersection C ε = ((Finset.univ.filter (fun p => Even (morseIndex C p))).card : ℤ)
      - ((Finset.univ.filter (fun p => ¬ Even (morseIndex C p))).card : ℤ) := by
  unfold intersection
  simp_rw [sign_eq C ε hε]
  rw [Finset.sum_ite]
  simp [sub_eq_add_neg]

lemma euler_eq (C : Charts n k) (D : Fold C) :
    eulerIndex C D = (Fintype.card (Pos C) : ℤ) - (Fintype.card (Neg C) : ℤ) := by
  unfold eulerIndex
  have h1 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Dᴴ.mulVecLin
  have hr : Dᴴ.rank = D.rank := rank_conjTranspose D
  unfold Matrix.rank at hr
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

theorem part1 {n k : ℕ} (C : Charts n k) (ε : ℝ) (hε : 0 < ε) :
    (∀ p, jac C ε p ≠ 0) ∧
      (∀ D : Fold C, intersection C ε = eulerIndex C D) ∧
      intersection C ε % 2 = (C.count : ℤ) % 2 := by
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin C.count))) (fun p => Even (morseIndex C p))
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  refine ⟨fun p => ?_, fun D => ?_, ?_⟩
  · rw [jac_eq]; exact mul_ne_zero (pow_ne_zero _ hε.ne') (pow_ne_zero _ (by norm_num))
  · rw [inter_eq C ε hε, euler_eq, Fintype.card_subtype, Fintype.card_subtype]
  · rw [inter_eq C ε hε]; omega

theorem part3 {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) : U.conjStarAlgEquiv '' {A : H →L[ℂ] H | IsCompactOperator A} =
      {B : K →L[ℂ] K | IsCompactOperator B} := by
  ext B
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (hA.comp_clm (U.symm.toContinuousLinearEquiv : K →L[ℂ] H)).clm_comp
      (U.toContinuousLinearEquiv : H →L[ℂ] K)
  · intro hB
    refine ⟨U.conjStarAlgEquiv.symm B, ?_, U.conjStarAlgEquiv.apply_symm_apply B⟩
    exact (hB.comp_clm (U.toContinuousLinearEquiv : H →L[ℂ] K)).clm_comp
      (U.symm.toContinuousLinearEquiv : K →L[ℂ] H)

theorem part5 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (p : T × T) : shift ε p ≠ p := by
  intro h
  have h' : p.1 + (ε : T) = p.1 := congrArg Prod.fst h
  have hz : (ε : T) = 0 := by simpa using h'
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 hz
  simp only [zsmul_eq_mul, mul_one] at hm
  have a : (0:ℝ) < m := hm ▸ h0
  have b : (m:ℝ) < 1 := hm ▸ h1
  have a' : 0 < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  omega

theorem part4 (ε : ℝ) (hε : 0 < ε) : intersection sphere ε = 2 ∧
    intersection (torus 2) ε = 0 ∧ intersection (torus 3) ε = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [inter_eq _ ε hε] <;> decide

end OMA.S_mo_376572.Pf

open OMA.S_mo_376572 OMA.S_mo_376572.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_376572.main := by
  refine ⟨fun C ε hε => part1 C ε hε, ?_, fun U => part3 U, part4, part5⟩
  intro n k I C D ε hε
  congr 1
  funext i
  rw [(part1 (C i) (ε i) (hε i)).2.1 (D i)]

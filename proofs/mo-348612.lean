import OMAStatements.S_mo_348612
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
open OMA.S_mo_348612

lemma cases6 : ∀ h : Equiv.Perm (Fin 3), h = 1 ∨ h = σ ∨ h = σ * σ ∨ h = Equiv.swap 0 1 ∨ h = Equiv.swap 1 2 ∨ h = Equiv.swap 2 0 := by
  decide +kernel

lemma coeff_e (g h : Equiv.Perm (Fin 3)) : (e g).coeff h = if g = h then 1 else 0 := by
  simp [e, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_comb (a b c d : ℂ) (h : Equiv.Perm (Fin 3)) :
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff h =
      a * (if (1 : Equiv.Perm (Fin 3)) = h then 1 else 0) + b * (if σ = h then 1 else 0)
      + c * (if σ * σ = h then 1 else 0)
      + d * ((if Equiv.swap 0 1 = h then 1 else 0) + (if Equiv.swap 1 2 = h then 1 else 0) + (if Equiv.swap 2 0 = h then 1 else 0)) := by
  simp only [t, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, coeff_e, smul_eq_mul, mul_add]

lemma coeff_l (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (h : Equiv.Perm (Fin 3)) :
    (e σ * f).coeff h = f.coeff (σ⁻¹ * h) := by
  simp [e]

lemma coeff_r (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (h : Equiv.Perm (Fin 3)) :
    (f * e σ).coeff h = f.coeff (h * σ⁻¹) := by
  simp [e]

lemma perm_facts :
    σ⁻¹ * 1 = σ * σ ∧ σ⁻¹ * σ = 1 ∧ σ⁻¹ * (σ * σ) = σ ∧
    σ⁻¹ * Equiv.swap 0 1 = Equiv.swap 2 0 * σ⁻¹ ∧ 
    σ⁻¹ * Equiv.swap 1 2 = Equiv.swap 0 1 * σ⁻¹ ∧ 
    σ⁻¹ * Equiv.swap 2 0 = Equiv.swap 1 2 * σ⁻¹ := by
  decide +kernel

lemma ne_0_1 : (((1) : Equiv.Perm (Fin 3)) = (σ)) ↔ False := by
  decide +kernel
lemma ne_0_2 : (((1) : Equiv.Perm (Fin 3)) = (σ * σ)) ↔ False := by
  decide +kernel
lemma ne_0_3 : (((1) : Equiv.Perm (Fin 3)) = (Equiv.swap 0 1)) ↔ False := by
  decide +kernel
lemma ne_0_4 : (((1) : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2)) ↔ False := by
  decide +kernel
lemma ne_0_5 : (((1) : Equiv.Perm (Fin 3)) = (Equiv.swap 2 0)) ↔ False := by
  decide +kernel
lemma ne_1_0 : (((σ) : Equiv.Perm (Fin 3)) = (1)) ↔ False := by
  decide +kernel
lemma ne_1_2 : (((σ) : Equiv.Perm (Fin 3)) = (σ * σ)) ↔ False := by
  decide +kernel
lemma ne_1_3 : (((σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 0 1)) ↔ False := by
  decide +kernel
lemma ne_1_4 : (((σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2)) ↔ False := by
  decide +kernel
lemma ne_1_5 : (((σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 2 0)) ↔ False := by
  decide +kernel
lemma ne_2_0 : (((σ * σ) : Equiv.Perm (Fin 3)) = (1)) ↔ False := by
  decide +kernel
lemma ne_2_1 : (((σ * σ) : Equiv.Perm (Fin 3)) = (σ)) ↔ False := by
  decide +kernel
lemma ne_2_3 : (((σ * σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 0 1)) ↔ False := by
  decide +kernel
lemma ne_2_4 : (((σ * σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2)) ↔ False := by
  decide +kernel
lemma ne_2_5 : (((σ * σ) : Equiv.Perm (Fin 3)) = (Equiv.swap 2 0)) ↔ False := by
  decide +kernel
lemma ne_3_0 : (((Equiv.swap 0 1) : Equiv.Perm (Fin 3)) = (1)) ↔ False := by
  decide +kernel
lemma ne_3_1 : (((Equiv.swap 0 1) : Equiv.Perm (Fin 3)) = (σ)) ↔ False := by
  decide +kernel
lemma ne_3_2 : (((Equiv.swap 0 1) : Equiv.Perm (Fin 3)) = (σ * σ)) ↔ False := by
  decide +kernel
lemma ne_3_4 : (((Equiv.swap 0 1) : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2)) ↔ False := by
  decide +kernel
lemma ne_3_5 : (((Equiv.swap 0 1) : Equiv.Perm (Fin 3)) = (Equiv.swap 2 0)) ↔ False := by
  decide +kernel
lemma ne_4_0 : (((Equiv.swap 1 2) : Equiv.Perm (Fin 3)) = (1)) ↔ False := by
  decide +kernel
lemma ne_4_1 : (((Equiv.swap 1 2) : Equiv.Perm (Fin 3)) = (σ)) ↔ False := by
  decide +kernel
lemma ne_4_2 : (((Equiv.swap 1 2) : Equiv.Perm (Fin 3)) = (σ * σ)) ↔ False := by
  decide +kernel
lemma ne_4_3 : (((Equiv.swap 1 2) : Equiv.Perm (Fin 3)) = (Equiv.swap 0 1)) ↔ False := by
  decide +kernel
lemma ne_4_5 : (((Equiv.swap 1 2) : Equiv.Perm (Fin 3)) = (Equiv.swap 2 0)) ↔ False := by
  decide +kernel
lemma ne_5_0 : (((Equiv.swap 2 0) : Equiv.Perm (Fin 3)) = (1)) ↔ False := by
  decide +kernel
lemma ne_5_1 : (((Equiv.swap 2 0) : Equiv.Perm (Fin 3)) = (σ)) ↔ False := by
  decide +kernel
lemma ne_5_2 : (((Equiv.swap 2 0) : Equiv.Perm (Fin 3)) = (σ * σ)) ↔ False := by
  decide +kernel
lemma ne_5_3 : (((Equiv.swap 2 0) : Equiv.Perm (Fin 3)) = (Equiv.swap 0 1)) ↔ False := by
  decide +kernel
lemma ne_5_4 : (((Equiv.swap 2 0) : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2)) ↔ False := by
  decide +kernel

lemma vals (a b c d : ℂ) :
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff 1 = a ∧
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff σ = b ∧
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff (σ * σ) = c ∧
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff (Equiv.swap 0 1) = d ∧
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff (Equiv.swap 1 2) = d ∧
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff (Equiv.swap 2 0) = d := by
  simp only [coeff_comb, ne_0_1, ne_0_2, ne_0_3, ne_0_4, ne_0_5, ne_1_0, ne_1_2, ne_1_3, ne_1_4, ne_1_5, ne_2_0, ne_2_1, ne_2_3, ne_2_4, ne_2_5, ne_3_0, ne_3_1, ne_3_2, ne_3_4, ne_3_5, ne_4_0, ne_4_1, ne_4_2, ne_4_3, ne_4_5, ne_5_0, ne_5_1, ne_5_2, ne_5_3, ne_5_4, if_true, if_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma conj_facts :
    σ⁻¹ * Equiv.swap 0 1 = Equiv.swap 1 2 ∧ Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 2 0 ∧
    σ⁻¹ * Equiv.swap 1 2 = Equiv.swap 2 0 ∧ Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 0 1 ∧
    σ⁻¹ * Equiv.swap 2 0 = Equiv.swap 0 1 ∧ Equiv.swap 2 0 * σ⁻¹ = Equiv.swap 1 2 := by
  decide +kernel

lemma comm_facts :
    σ * Equiv.swap 0 1 = Equiv.swap 1 2 * σ ∧ σ * Equiv.swap 1 2 = Equiv.swap 2 0 * σ ∧
    σ * Equiv.swap 2 0 = Equiv.swap 0 1 * σ := by
  decide +kernel

def cent : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) where
  carrier := {f | e σ * f = f * e σ}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_smul_comm, smul_mul_assoc, hf]

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨?_, ?_⟩
  · intro f
    constructor
    · intro hc
      have c : ∀ h, f.coeff (σ⁻¹ * h) = f.coeff (h * σ⁻¹) := fun h => by
        have := congrArg (fun x => MonoidAlgebra.coeff x h) hc
        simpa [coeff_l, coeff_r] using this
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := conj_facts
      have k1 := c (Equiv.swap 0 1)
      have k2 := c (Equiv.swap 1 2)
      have k3 := c (Equiv.swap 2 0)
      rw [c1, c2] at k1
      rw [c3, c4] at k2
      rw [c5, c6] at k3
      have hf : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ)
          + f.coeff (Equiv.swap 0 1) • t := by
        apply MonoidAlgebra.coeff_injective
        apply Finsupp.ext
        intro h
        obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vals (f.coeff 1) (f.coeff σ) (f.coeff (σ * σ))
          (f.coeff (Equiv.swap 0 1))
        rcases cases6 h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact v1.symm
        · exact v2.symm
        · exact v3.symm
        · exact v4.symm
        · rw [v5]; exact k3.symm
        · rw [v6]; exact k2
      rw [hf]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      all_goals refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      all_goals simp
    · intro hf
      have : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤ cent := by
        rw [Submodule.span_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        show e σ * g = g * e σ
        obtain ⟨d1, d2, d3⟩ := comm_facts
        rcases hg with rfl | rfl | rfl | rfl
        · simp [e, MonoidAlgebra.single_mul_single]
        · simp [e, MonoidAlgebra.single_mul_single]
        · simp [e, MonoidAlgebra.single_mul_single, mul_assoc]
        · simp only [t, e, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, d1, d2, d3]
          abel
      exact this hf
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • e 1 + g 1 • e σ + g 2 • e (σ * σ) + g 3 • t = 0 := by
      simpa [Fin.sum_univ_four] using hg
    obtain ⟨v1, v2, v3, v4, -, -⟩ := vals (g 0) (g 1) (g 2) (g 3)
    rw [hg'] at v1 v2 v3 v4
    intro i
    fin_cases i
    · simpa using v1.symm
    · simpa using v2.symm
    · simpa using v3.symm
    · simpa using v4.symm

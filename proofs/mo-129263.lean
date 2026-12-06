import OMAStatements.S_mo_129263
import Mathlib.Tactic

open Finset OMA.S_mo_129263

-- The `n`-subsets of `s` avoiding `i` are the `n`-subsets of `s.erase i`.
lemma mo129263_filter_not_mem (s : Finset ℕ) (n i : ℕ) :
    (s.powersetCard n).filter (fun A => i ∉ A) = (s.erase i).powersetCard n := by
  ext A
  simp only [mem_filter, mem_powersetCard, subset_erase]
  tauto

-- Complement count: the `n`-subsets of `s` containing `i`, plus those avoiding it.
lemma mo129263_count_mem (s : Finset ℕ) (n i : ℕ) (hi : i ∈ s) :
    ((s.powersetCard n).filter (fun A => i ∈ A)).card + (s.card - 1).choose n
      = s.card.choose n := by
  have h := card_filter_add_card_filter_not (s := s.powersetCard n) (fun A => i ∈ A)
  rw [mo129263_filter_not_mem, card_powersetCard, card_powersetCard, card_erase_of_mem hi] at h
  exact h

lemma mo129263_card_U : U.card = 100 := by simp [U]

-- The number of `33`-subsets of `U` containing a given point is `C(99, 32)`.
lemma mo129263_count_one (i : ℕ) (hi : i ∈ U) :
    ((U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
  have h := mo129263_count_mem U 33 i hi
  rw [mo129263_card_U] at h
  norm_num at h
  have h2 : Nat.choose 100 33 = Nat.choose 99 32 + Nat.choose 99 33 := Nat.choose_succ_succ' 99 32
  omega

-- The number of `33`-subsets of `U` containing two given distinct points is `C(98, 31)`.
lemma mo129263_count_two (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card = Nat.choose 98 31 := by
  have h1 := card_filter_add_card_filter_not
    (s := (U.powersetCard 33).filter (fun A => i ∈ A)) (fun A => j ∈ A)
  rw [filter_filter, mo129263_count_one i hi, filter_comm, mo129263_filter_not_mem] at h1
  have h2 := mo129263_count_mem (U.erase j) 33 i (mem_erase.mpr ⟨hij, hi⟩)
  rw [card_erase_of_mem hj, mo129263_card_U] at h2
  norm_num at h2
  have e1 : Nat.choose 99 33 = Nat.choose 98 32 + Nat.choose 98 33 := Nat.choose_succ_succ' 98 32
  have e2 : Nat.choose 99 32 = Nat.choose 98 31 + Nat.choose 98 32 := Nat.choose_succ_succ' 98 31
  omega

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have a1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have a2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  have pos : (0 : ℚ) < (Nat.choose 100 33 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by norm_num)
  have b1 : (Nat.choose 99 32 : ℚ) = 33 / 100 * (Nat.choose 100 33 : ℚ) := by linarith
  have b2 : (Nat.choose 98 31 : ℚ) = 8 / 75 * (Nat.choose 100 33 : ℚ) := by linarith
  constructor
  · unfold prob
    rw [mo129263_count_one i hi, card_powersetCard, mo129263_card_U, if_pos hi, b1]
    field_simp
    norm_num
  · unfold prob
    rw [mo129263_count_two i j hi hj hij, card_powersetCard, mo129263_card_U,
      if_pos ⟨hi, hj⟩, b2]
    field_simp
    norm_num

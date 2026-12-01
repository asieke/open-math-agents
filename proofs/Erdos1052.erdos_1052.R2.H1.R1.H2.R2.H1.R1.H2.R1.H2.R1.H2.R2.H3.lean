import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H3 := by
  intro n hn
  have h2dvd : 2 ∣ n := by
    by_cases ha : n.factorization 2 < 5
    · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn ha with rfl | rfl | rfl <;> norm_num
    · have h2 : 2 ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      exact Nat.dvd_of_mem_primeFactors h2
  have hnpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hnpos.ne'⟩
  have hodd : Odd (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) := by
    obtain ⟨h, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
    exact h
  have hSsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors :=
    filter_subset _ _
  have h2notS : 2 ∉ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    simp
  have h2T : 2 ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) :=
    mem_sdiff.mpr ⟨h2mem, h2notS⟩
  have hTerase : (n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).erase 2
      = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    simp only [mem_erase, mem_sdiff, mem_filter]
    tauto
  have splitT : ∀ f : ℕ → ℕ,
      (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p)
        = f 2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p := by
    intro f
    rw [← mul_prod_erase _ _ h2T, hTerase]
  have hglob : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
    obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rwa [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hself : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
  have hS1 : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p))
      = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
  have hS2 : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
  have key1 : (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p))
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) = 2 * n := by
    calc _ = (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p))
          * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p)) := by rw [hS1]
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := prod_sdiff hSsub
      _ = 2 * n := hglob
  have key2 : (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p)
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) = n := by
    calc _ = (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p)
          * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p) := by rw [hS2]
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := prod_sdiff hSsub
      _ = n := hself
  have hL : ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)))
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) = 2 * n := by
    have h := splitT (fun p => 1 + p ^ n.factorization p)
    rw [← h]
    exact key1
  have hR : (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q))
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) = 2 * n := by
    have h := splitT (fun p => p ^ n.factorization p)
    rw [← h]
    calc (2 * (∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p))
          * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)
        = 2 * ((∏ p ∈ n.primeFactors \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p)
          * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)) := by ring
      _ = 2 * n := by rw [key2]
  have hbal : ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)))
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))
      = (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q))
        * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) :=
    hL.trans hR.symm
  have hprime : ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q.Prime ∧ q ≠ 2 :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hu : 0 < (1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) :=
    Nat.mul_pos (by positivity) (prod_pos fun q _ => by positivity)
  have hsupp : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      ⊆ Finset.Icc 3 ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) :=
    OMA.R_Erdos1052_erdos_1052_R2.support_bound hu hprime hbal
  exact ⟨hodd, hbal, hsupp⟩

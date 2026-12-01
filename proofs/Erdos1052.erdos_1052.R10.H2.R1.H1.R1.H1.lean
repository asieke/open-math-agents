import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R10_H2_R1 hiding H1 H2 H3 main

lemma udivSum_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

lemma udivSum_eq_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d =
      (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
  rw [proper_eq_erase]
  exact (Finset.sum_erase_add _ _ (self_mem_udiv hn)).symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, prod_eq_two_mul h⟩
  · rintro ⟨hpos, hprod⟩
    have htotal : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
      rw [udivSum_eq_prod hpos.ne']
      exact hprod
    have hsplit := udivSum_eq_proper_add hpos.ne'
    have hproper : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d = n := by omega
    exact ⟨hproper, hpos⟩

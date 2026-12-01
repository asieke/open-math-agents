import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A Bprime W c C n hn hW hB2 hAcard
  have hApos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h] at hAcard
      simp at hAcard
      omega
    · exact h
  have hAne : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨u0, hu0⟩ := hAne
  have hW0 := hW u0 hu0
  have hBne : Bprime.Nonempty := by
    have hne : (W u0).Nonempty := Finset.card_pos.mp (by rw [hW0.2]; norm_num)
    obtain ⟨a0, ha0⟩ := hne
    exact ⟨a0, hW0.1 ha0⟩
  obtain ⟨a, haB, hamax⟩ := Finset.exists_max_image Bprime
    (fun b => (A.filter (fun u => b ∈ W u)).card) hBne
  have hsum : ∑ b ∈ Bprime, (A.filter (fun u => b ∈ W u)).card = 4 * A.card := by
    have step1 : ∀ b ∈ Bprime, (A.filter (fun u => b ∈ W u)).card
        = ∑ u ∈ A, (if b ∈ W u then (1 : ℕ) else 0) := by
      intro b hb
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    have step2 : ∀ u ∈ A, (∑ b ∈ Bprime, (if b ∈ W u then (1 : ℕ) else 0)) = 4 := by
      intro u hu
      have huW := hW u hu
      have hfilter : Bprime.filter (fun b => b ∈ W u) = W u := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨huW.1 h, h⟩
      rw [← Finset.sum_filter, hfilter, ← Finset.card_eq_sum_ones, huW.2]
    rw [Finset.sum_congr rfl step2, Finset.sum_const, smul_eq_mul]
    ring
  have hle : 4 * A.card ≤ Bprime.card * (A.filter (fun u => a ∈ W u)).card := by
    rw [← hsum]
    calc ∑ b ∈ Bprime, (A.filter (fun u => b ∈ W u)).card
        ≤ ∑ b ∈ Bprime, (A.filter (fun u => a ∈ W u)).card :=
          Finset.sum_le_sum (fun b hb => hamax b hb)
      _ = Bprime.card * (A.filter (fun u => a ∈ W u)).card := by
          rw [Finset.sum_const, smul_eq_mul]
  refine ⟨a, haB, ?_⟩
  have h48 : 48 * n ≤ c * Bprime.card * (A.filter (fun u => a ∈ W u)).card := by
    calc 48 * n = 4 * (12 * n) := by ring
      _ ≤ 4 * (c * A.card) := Nat.mul_le_mul_left 4 hAcard
      _ = c * (4 * A.card) := by ring
      _ ≤ c * (Bprime.card * (A.filter (fun u => a ∈ W u)).card) :=
          Nat.mul_le_mul_left c hle
      _ = c * Bprime.card * (A.filter (fun u => a ∈ W u)).card := by ring
  have hsq : (48 * n) ^ 2
      ≤ (c * Bprime.card * (A.filter (fun u => a ∈ W u)).card) ^ 2 :=
    Nat.pow_le_pow_left h48 2
  have hbound : (c * Bprime.card * (A.filter (fun u => a ∈ W u)).card) ^ 2
      ≤ (c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2) * n := by
    calc (c * Bprime.card * (A.filter (fun u => a ∈ W u)).card) ^ 2
        = (c ^ 2 * (A.filter (fun u => a ∈ W u)).card ^ 2) * Bprime.card ^ 2 := by ring
      _ ≤ (c ^ 2 * (A.filter (fun u => a ∈ W u)).card ^ 2) * (C * n) :=
          Nat.mul_le_mul_left _ hB2
      _ = (c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2) * n := by ring
  have hfinal : (2304 * n) * n
      ≤ (c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2) * n := by
    have heq : (48 * n) ^ 2 = (2304 * n) * n := by ring
    rw [heq] at hsq
    exact le_trans hsq hbound
  exact Nat.le_of_mul_le_mul_right hfinal hn

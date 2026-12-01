import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
import Mathlib

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A Bprime W c C n hn hW hB2 hAcard
  have hApos : 0 < A.card := by
    by_contra! hz
    simp [show A.card = 0 by omega] at hAcard
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hApos
  have hBne := (Finset.card_pos.mp (show 0 < (W u).card by rw [(hW u hu).2]; decide)).mono (hW u hu).1
  obtain ⟨a, haB, hamax⟩ := Finset.exists_max_image Bprime
    (fun b => (A.filter (fun u => b ∈ W u)).card) hBne
  let m := (A.filter (fun u => a ∈ W u)).card
  have hle : A.card * 4 ≤ Bprime.card * m := by
    apply Finset.card_mul_le_card_mul (fun u b => b ∈ W u) _ hamax
    intro u hu
    have he : Bprime.bipartiteAbove (fun v b => b ∈ W v) u = W u := by
      ext b
      exact ⟨fun hb => (Finset.mem_filter.mp hb).2,
        fun hb => Finset.mem_filter.mpr ⟨(hW u hu).1 hb, hb⟩⟩
    rw [he, (hW u hu).2]
  refine ⟨a, haB, ?_⟩
  change 2304 * n ≤ c ^ 2 * C * m ^ 2
  have h48 : 48 * n ≤ c * Bprime.card * m := by
    nlinarith only [hAcard, Nat.mul_le_mul_left c hle]
  apply Nat.le_of_mul_le_mul_right _ hn
  nlinarith only [Nat.pow_le_pow_left h48 2, Nat.mul_le_mul_left (c ^ 2 * m ^ 2) hB2]

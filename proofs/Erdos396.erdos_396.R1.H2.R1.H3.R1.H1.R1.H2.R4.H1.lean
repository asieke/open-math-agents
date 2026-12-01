import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4
import Mathlib

/-!
Proof of the primorial window alignment and upper-half digit-to-carry hypothesis.
-/

open Finset

lemma pow_succ_le_two_mul_mod (m p r : ℕ) (hp : Nat.Prime p)
    (h : p ≤ 2 * ((m / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ r := pow_pos hp0 r
  set A := p ^ r with hAdef
  set d := (m / A) % p with hddef
  set s := m % A with hsdef
  set q2 := (m / A) / p with hq2def
  have hs_lt : s < A := Nat.mod_lt m hA
  have hd_lt : d < p := Nat.mod_lt _ hp0
  have hm : m = A * (m / A) + s := (Nat.div_add_mod m A).symm
  have hq : m / A = p * q2 + d := (Nat.div_add_mod (m / A) p).symm
  have hPeq : p ^ (r + 1) = A * p := by rw [hAdef, pow_succ]
  have hm2 : m = p ^ (r + 1) * q2 + (d * A + s) := by
    rw [hm, hq, hPeq]
    ring
  have hrem_lt : d * A + s < p ^ (r + 1) := by
    rw [hPeq]
    nlinarith [hs_lt, hd_lt, hA, hp0, Nat.mul_lt_mul_of_lt_of_le hd_lt (le_refl A)]
  have hmod : m % p ^ (r + 1) = d * A + s := by
    rw [hm2, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have key : d * A ≤ m % p ^ (r + 1) := by rw [hmod]; omega
  calc p ^ (r + 1) = A * p := hPeq
    _ ≤ A * (2 * d) := Nat.mul_le_mul_left A h
    _ = 2 * (d * A) := by ring
    _ ≤ 2 * (m % p ^ (r + 1)) := Nat.mul_le_mul_left 2 key

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H1 := by
  refine ⟨?_, ?_⟩
  · intro k B hk hkB
    dsimp only
    set F := (k + 2).factorial with hFdef
    set P := ∏ q ∈ (range (B + 1)).filter Nat.Prime, q with hPdef
    set M := F ^ 2 * P with hMdef
    have hFge : k + 2 ≤ F := Nat.self_le_factorial _
    have hF2 : 2 ≤ F := by omega
    have hPpos : 0 < P := by
      rw [hPdef]
      apply Finset.prod_pos
      intro q hq
      have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
      exact hqprime.pos
    have hMge : F ^ 2 ≤ M := Nat.le_mul_of_pos_right _ hPpos
    have hMgt : k + 3 < M := by
      have hlt : k + 3 < F ^ 2 := by
        calc k + 3 < 2 * F := by omega
          _ ≤ F * F := Nat.mul_le_mul hF2 (le_refl F)
          _ = F ^ 2 := by ring
      omega
    refine ⟨hMgt, dvd_mul_right _ _, ?_, ?_⟩
    · intro p hp hpdvd
      have hpprime : Prime p := hp.prime
      rcases hp.dvd_mul.mp hpdvd with h | h
      · have hpf : p ∣ F := hp.dvd_of_dvd_pow h
        have hple : p ≤ k + 2 := hp.dvd_factorial.mp hpf
        omega
      · obtain ⟨q, hqmem, hqdiv⟩ := hpprime.exists_mem_finset_dvd h
        have hqfilter := Finset.mem_filter.mp hqmem
        have hqrange : q < B + 1 := Finset.mem_range.mp hqfilter.1
        have hqprime : q.Prime := hqfilter.2
        rcases (Nat.dvd_prime hqprime).mp hqdiv with h1 | h1
        · omega
        · omega
    · intro t j hj0 hjle p hp hkp hpB hdiv
      have hpmem : p ∈ (range (B + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpmem
      have hpM : p ∣ M := hpP.trans (dvd_mul_left P (F ^ 2))
      have hpMt : p ∣ M * (t + 1) := hpM.trans (dvd_mul_right M (t + 1))
      have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have hge : k + 3 ≤ M * (t + 1) := by omega
      set d := k + 3 - j with hddef
      have hdpos : 0 < d := by omega
      have hdlt : d < p := by omega
      have hsub_eq : M * (t + 1) - (M * (t + 1) - (k + 3) + j) = d := by omega
      have hpd : p ∣ d := by
        have hsub := Nat.dvd_sub hpMt hdiv
        rwa [hsub_eq] at hsub
      have hple : p ≤ d := Nat.le_of_dvd hdpos hpd
      omega
  · intro m p r hp hle
    have hpow : p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := pow_succ_le_two_mul_mod m p r hp hle
    have hpow2 : p ^ (r + 1) ≤ 2 * m :=
      hpow.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
    have hlog : r + 1 ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp.one_lt hpow2
    have hmem : r + 1 ∈ (Ico 1 (Nat.log p (2 * m) + 1)).filter
        (fun j => p ^ j ≤ 2 * (m % p ^ j)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, hpow⟩
      rw [Finset.mem_Ico]
      omega
    exact Finset.one_le_card.mpr ⟨r + 1, hmem⟩

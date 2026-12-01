import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63

/-! The balance equation forces every prime divisor of the left side coprime to D into S. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H1 := by
  intro D u S hS balance p hp hD h
  have hleft : p ∣ u * (∏ s ∈ S, (1 + s)) := by
    rcases h with hu | ⟨s, hs, hshift⟩
    · exact dvd_mul_of_dvd_left hu _
    · exact dvd_mul_of_dvd_right
        (hshift.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1 + t) hs)) _
  rw [balance] at hleft
  have hprod := (hp.dvd_mul.mp hleft).resolve_left hD
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprod
  exact (Nat.prime_dvd_prime_iff_eq hp (hS s hs)).mp hps ▸ hs

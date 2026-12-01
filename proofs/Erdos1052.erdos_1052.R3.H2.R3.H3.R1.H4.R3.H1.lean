import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3

/-! The first invariant follows from the residue of the prime power modulo four. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3.H1 := by
  intro p e hp hp₂ h
  have hpow : p ^ e % 4 = 1 := by
    rcases h with ⟨t, rfl⟩ | h₁
    · obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp₂).pow (n := t)
      rw [pow_add, hk]
      have hs : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
      simp [hs]
    · have hm : p ≡ 1 [MOD 4] := h₁
      change p ^ e ≡ 1 [MOD 4]
      simpa only [one_pow] using hm.pow e
  let u := p ^ e / 4
  have heq : 1 + p ^ e = 2 * (2 * u + 1) := by dsimp [u]; omega
  have hodd : ¬ 2 ∣ 2 * u + 1 := by omega
  rw [heq, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd,
    Nat.add_zero]

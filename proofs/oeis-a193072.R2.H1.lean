import OMAReductions.R_oeis_a193072_R2

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro N hN
  obtain ⟨hodd, hprime, hlarge, hcomp⟩ := hN
  constructor
  · by_contra! h
    interval_cases N
    · simp at hodd
    · simp at hlarge
  · intro hpow
    obtain ⟨p, e, hp, _, rfl⟩ := (isPrimePow_nat_iff N).mp hpow
    rw [← pow_mul] at hprime hcomp
    have hc : (sigma 1 (p ^ (e * 2))).Coprime p := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_succ, Nat.coprime_mul_left_add_left]
      exact Nat.coprime_one_left p
    apply hcomp
    simpa only [(hc.pow_right (e * 2)).gcd_eq_one, Nat.div_one] using hprime

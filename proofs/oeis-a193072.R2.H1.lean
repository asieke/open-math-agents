import OMAReductions.R_oeis_a193072_R2

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  rintro N ⟨hodd, hprime, hlarge, hcomp⟩
  constructor
  · by_contra! h
    interval_cases N <;> simp_all
  · rw [isPrimePow_nat_iff]
    rintro ⟨p, e, hp, _, rfl⟩
    rw [← pow_mul] at hprime hcomp
    have hc : (sigma 1 (p ^ (e * 2))).Coprime p := by
      simp [sigma_one_apply_prime_pow hp, geom_sum_succ ]
    apply hcomp
    simpa [(hc.pow_right _).gcd_eq_one] using hprime

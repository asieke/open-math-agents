import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41

/-! The least odd prime factor of a unitary perfect number is Mersenne if its exponent is one. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src cop2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hd
  have hfactor : r ∣ 1 + p ^ n.factorization p := by
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using hd
  have hrn : r ∣ n := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hfactor)
  have hpr := hmin r (hr.mem_primeFactors hrn hn.2.ne') hr2
  have hbound := two_mul_le hr hr2 (Nat.prime_of_mem_primeFactors hp) hp2 hd
  have := hr.two_le
  omega

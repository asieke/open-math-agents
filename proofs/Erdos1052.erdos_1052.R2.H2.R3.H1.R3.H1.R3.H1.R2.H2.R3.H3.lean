import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3.H3 := by
  intro c a S hc ha hS heq
  have oddp (p) (hp : p ∈ S) : Odd p := by
    apply Nat.odd_iff.mpr
    apply (hS p hp).1.eq_two_or_odd.resolve_left
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let weight (p : ℕ) := (if p % 4 = 3 then 1 else 0) + 1
  have local_dvd (p) (hp : p ∈ S) : 2 ^ weight p ∣ 1 + p := by
    have := Nat.odd_iff.mp (oddp p hp)
    by_cases h : p % 4 = 3 <;> norm_num [weight, h] <;> omega
  have powers := prod_dvd_prod_of_dvd _ _ local_dvd
  rw [prod_pow_eq_pow_sum] at powers
  have factors : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← heq]
    exact dvd_mul_left _ _
  have cop : Nat.Coprime 2 (c * ∏ p ∈ S, p) :=
    hc.coprime_two_left.mul_right (Nat.Coprime.prod_right fun p hp => (oddp p hp).coprime_two_left)
  have total := powers.trans factors
  rw [show (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ring] at total
  have bound := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((cop.pow_left _).dvd_of_dvd_mul_right total)
  simpa [weight, sum_add_distrib] using bound

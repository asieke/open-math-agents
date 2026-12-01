import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

lemma aux_ineq (u d : ℕ) (hu : 4 ≤ u) (hd : 3 ≤ d) : (u + 1) * d < u ^ d + 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
      nlinarith [sq_nonneg (u : ℤ), hu]
  | succ d hd ih =>
      have h1 : u ≤ u ^ d := Nat.le_self_pow (by omega) u
      have h2 : 1 ≤ u ^ d := Nat.one_le_pow d u (by omega)
      rw [pow_succ]
      nlinarith [ih, h1, hu, h2, Nat.mul_le_mul_right (u ^ d) hu]

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1.H1 := by
  intro u d hu heven hd hodd
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show u + 1 ≠ 1 by omega)
  have hpN : p ∣ u ^ d + 1 := by
    refine hpdvd.trans ?_
    have h := Odd.nat_add_dvd_pow_add_pow u 1 hodd
    simpa using h
  have hpodd : Odd p := by
    refine hp.odd_of_ne_two ?_
    intro hpe
    subst hpe
    have h2u : 2 ∣ u := even_iff_two_dvd.mp heven
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2u).mpr hpdvd)
  have hpu : ¬ p ∣ u := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hpdvd)
  haveI : Fact p.Prime := ⟨hp⟩
  set N : ℕ := u ^ d + 1 with hNdef
  set e : ℕ := padicValNat p N with hedef
  have hpowdvd : p ^ e ∣ N := pow_padicValNat_dvd
  have hNpos : 0 < N := by omega
  set t : ℕ := N / p ^ e with htdef
  have hNeq : p ^ e * t = N := Nat.mul_div_cancel' hpowdvd
  have htpos : 0 < t := Nat.div_pos (Nat.le_of_dvd hNpos hpowdvd) (pow_pos hp.pos e)
  have hpt : ¬ p ∣ t := by
    intro hpt
    have hsucc : p ^ (e + 1) ∣ N := by
      rw [pow_succ]
      rw [← hNeq]
      exact Nat.mul_dvd_mul (dvd_refl _) hpt
    exact pow_succ_padicValNat_not_dvd (by omega : N ≠ 0) hsucc
  by_cases ht1 : t = 1
  · exfalso
    have hNpow : N = p ^ e := by rw [← hNeq, ht1, mul_one]
    have hlte : e = padicValNat p (u + 1) + padicValNat p d := by
      have h := padicValNat.pow_add_pow (x := u) (y := 1) hpodd hpdvd hpu hodd
      simpa [hNdef, hedef] using h
    have hle1 : p ^ padicValNat p (u + 1) ≤ u + 1 :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hle2 : p ^ padicValNat p d ≤ d :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hle : N ≤ (u + 1) * d := by
      rw [hNpow, hlte, pow_add]
      exact Nat.mul_le_mul hle1 hle2
    have hlt := aux_ineq u d hu hd
    omega
  · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
    have htN : t ∣ N := ⟨p ^ e, by rw [mul_comm]; exact hNeq.symm⟩
    have hqN : q ∣ u ^ d + 1 := hqt.trans htN
    have hpq : p ≠ q := fun h => hpt (h ▸ hqt)
    exact ⟨p, q, hp, hq, hpq, hpN, hqN⟩

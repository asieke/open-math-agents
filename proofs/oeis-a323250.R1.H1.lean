import OMAReductions.R_oeis_a323250_R1

open OMA.R_oeis_a323250_R1

theorem OMA.solution : OMA.R_oeis_a323250_R1.H1 := by
  intro p e r hp he hr hcop h
  have cp := (hp.coprime_iff_not_dvd.mpr hcop).pow_left e
  have count : (p^e * r).divisors.card ≤ (e + 1) * r := by
    rw [cp.card_divisors_mul, tau_pow hp]
    exact Nat.mul_le_mul_left _ (Nat.card_divisors_le_self r)
  have cap := pow_lt_sigma (e := e) hp (by omega)
  have reduced := local_reduced hp he hcop h
  refine ⟨?_, ?_, reduced⟩
  · by_contra! small
    have grow : e + 1 < p^(e-2) * r^2 := calc
      e + 1 < p^(e-2) * 4 := by
        have := Nat.lt_pow_self (n := e-2) hp.one_lt
        omega
      _ ≤ p^(e-2) * r^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    have below : (p^e * r).divisors.card < p^(e-2) * r^3 := calc
      (p^e * r).divisors.card ≤ (e + 1) * r := count
      _ < (p^(e-2) * r^2) * r := Nat.mul_lt_mul_of_pos_right grow (by omega)
      _ = p^(e-2) * r^3 := by rw [pow_succ r 2, mul_assoc]
    have bound : p^(e-2) * r^3 ≤ p^e := calc
      p^(e-2) * r^3 ≤ p^(e-2) * p^2 := Nat.mul_le_mul_left _ small
      _ = p^e := by rw [← pow_add, Nat.sub_add_cancel he]
    have lt := bound.trans_lt cap
    exact below.ne (reduced.eq_of_lt_of_lt lt (below.trans lt)).symm
  · intro t ht
    by_contra! high
    have rt := ht.trans (Nat.pow_le_pow_left hp.two_le t)
    have cube : r^3 ≤ p^e := calc
      r^3 ≤ (p^t)^3 := Nat.pow_le_pow_left rt 3
      _ = p^(t*3) := (pow_mul p t 3).symm
      _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
    let s := e - (t + 5)
    have split : s + 2 + t + 3 = e := by dsimp [s]; omega
    have grow : e + 1 ≤ p^s * p^2 := calc
      e + 1 ≤ p^s * 4 := by
        have := Nat.lt_pow_self (n := s) hp.one_lt
        omega
      _ ≤ p^s * p^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le 2)
    have bound : (p^e * r).divisors.card * p^3 ≤ p^e := calc
      (p^e * r).divisors.card * p^3 ≤ ((e + 1) * r) * p^3 :=
        Nat.mul_le_mul_right _ count
      _ ≤ ((p^s * p^2) * p^t) * p^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul grow rt)
      _ = p^e := by rw [← pow_add, ← pow_add, ← pow_add, split]
    have eqn := (local_cofactor hp hcop h).eq_of_lt_of_lt (cube.trans_lt cap) (bound.trans_lt cap)
    apply hcop
    apply hp.dvd_of_dvd_pow (n := 3)
    rw [eqn]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 3 ≠ 0)) _

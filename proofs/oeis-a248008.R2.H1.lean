import OMAReductions.R_oeis_a248008_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := by
  intro n D hnD hcop hdvd
  refine ⟨D - n, Nat.sub_pos_of_lt hnD, ?_⟩
  have hsum : D - n + n = D := Nat.sub_add_cancel hnD.le
  have hcop2 : Nat.Coprime (D - n) n := (Nat.coprime_sub_self_left hnD.le).2 hcop
  have hmul : sigma 1 ((D - n) * n) = sigma 1 (D - n) * sigma 1 n :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
  rw [hsum, hmul]
  exact dvd_mul_of_dvd_right hdvd (sigma 1 (D - n))

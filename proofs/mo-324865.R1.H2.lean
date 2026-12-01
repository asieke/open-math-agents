import OMAReductions.R_mo_324865_R1

open Finset Polynomial

namespace OMA.R_mo_324865_R1

lemma chord_at_multiple (t : ℝ) (k : ℕ) (hs : 0 ≤ Real.sin (k * t)) :
    ‖Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) ^ k - 1‖ =
      2 * Real.sin (k * t) := by
  rw [← Complex.exp_nat_mul]
  have h : (k : ℂ) * (Complex.I * ((2 * t : ℝ) : ℂ)) =
      Complex.I * ((2 * (k * t) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * (k * t) / 2 = k * t by ring,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma principal_product_norm {n m : ℕ} (hn : 3 ≤ n) (hnm : n < m) :
    1 < ‖∏ i ∈ range n, ∑ j ∈ range (i+1), Complex.exp (2 * Real.pi * Complex.I / m) ^ j‖ := by
  let t : ℝ := Real.pi / m
  let w := Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ))
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < t := div_pos Real.pi_pos hm
  have hmt : (m : ℝ) * t = Real.pi := by
    dsimp [t]
    field_simp
  have four_le : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hfour := (mul_le_mul_of_nonneg_right four_le ht.le).trans_eq hmt
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hroot : w = Complex.exp (2 * Real.pi * Complex.I / m) := by
    dsimp [w, t]
    congr 1
    push_cast
    ring
  have hprim : IsPrimitiveRoot w m := hroot ▸ Complex.isPrimitiveRoot_exp m (by omega)
  have hnorm (k : ℕ) (hk : 0 < k) (hkm : k < m) :
      ‖∑ j ∈ range k, w ^ j‖ = Real.sin (k * t) / Real.sin t := by
    have hk' : (k : ℝ) < m := by exact_mod_cast hkm
    have hkt := (mul_lt_mul_of_pos_right hk' ht).trans_eq hmt
    have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ (k : ℝ) * t) hkt.le
    have hden := chord_at_multiple t 1 (by simpa using hs.le)
    simp only [Nat.cast_one, one_mul, pow_one] at hden
    rw [geom_sum_eq (hprim.ne_one (by omega)), norm_div, chord_at_multiple t k hnonneg, hden]
    ring
  -- Reflect angles above π/2 before applying monotonicity of sine.
  have hbound (i : ℕ) (hi : i ∈ range n) : 1 ≤ ‖∑ j ∈ range (i+1), w ^ j‖ := by
    have hi' := mem_range.mp hi
    let k := i + 1
    have hk : 0 < k := Nat.succ_pos _
    have hkm : k < m := by dsimp [k]; omega
    change 1 ≤ ‖∑ j ∈ range k, w ^ j‖
    rw [hnorm k hk hkm, one_le_div hs]
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have hlo := mul_le_mul_of_nonneg_right hk₁ ht.le
    have hhi := (mul_le_mul_of_nonneg_right hk₂ ht.le).trans_eq hmt
    by_cases hhalf : (k : ℝ) * t ≤ Real.pi / 2
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hhalf <;> linarith
    · rw [← Real.sin_pi_sub ((k : ℝ) * t)]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  -- The length-two factor gives strict inequality since m ≥ 4.
  have htwo : 1 < ‖∑ j ∈ range 2, w ^ j‖ := by
    rw [hnorm 2 (by decide) (by omega), one_lt_div hs, Nat.cast_ofNat]
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  rw [← hroot, Complex.norm_prod]
  simpa only [prod_const_one] using
    (Finset.prod_lt_prod (f := fun _ : ℕ => (1 : ℝ)) (fun _ _ => zero_lt_one) hbound
      ⟨1, mem_range.mpr (by omega), htwo⟩)

lemma transfer_product {z w : ℂ} {m : ℕ} (hm : 0 < m)
    (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w m) (n : ℕ)
    (h : (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) = -1) :
    (∏ i ∈ range n, ∑ j ∈ range (i+1), w^j) = -1 := by
  let P : ℚ[X] := (∏ i ∈ range n, ∑ j ∈ range (i+1), X^j) + 1
  have hev (u : ℂ) : aeval u P = (∏ i ∈ range n, ∑ j ∈ range (i+1), u^j) + 1 := by
    simp [P]
  have hmin : minpoly ℚ z = minpoly ℚ w :=
    (cyclotomic_eq_minpoly_rat hz hm).symm.trans (cyclotomic_eq_minpoly_rat hw hm)
  have hd : minpoly ℚ z ∣ P := minpoly.dvd_iff.mpr (by rw [hev, h]; ring)
  rw [hmin] at hd
  have he := minpoly.dvd_iff.mp hd
  rw [hev] at he
  linear_combination he

end OMA.R_mo_324865_R1

open OMA.R_mo_324865_R1

theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z _ hz bad
  by_cases hone : z = 1
  · subst z
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at bad
    have h : (((∏ i ∈ range n, (i+1) : ℕ) : ℂ) + 1) = 0 := by
      rw [Nat.cast_prod, bad]
      ring
    have hnat : (∏ i ∈ range n, (i+1) : ℕ) + 1 = 0 := by exact_mod_cast h
    omega
  have hn3 : 3 ≤ n := by
    by_contra! hsmall
    interval_cases n
    · norm_num [prod_range_succ, sum_range_succ] at bad
    · apply hone
      simpa [sum_range_succ] using hz
  have hsum : 0 < ∑ i ∈ range n, i := by
    exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum
      (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 1 < n)))
  let m := orderOf z
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hz) hsum
  have hprim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
  by_cases hmn : m ≤ n
  · have hm₁ : m ≠ 1 := fun h => hone (orderOf_eq_one_iff.mp h)
    have hzero := hprim.geom_sum_eq_zero (by omega)
    have hf : (∑ j ∈ range ((m-1)+1), z^j) = 0 := by
      rwa [show m - 1 + 1 = m by omega]
    have hp := Finset.prod_eq_zero (s := range n) (f := fun i => ∑ j ∈ range (i+1), z^j)
      (mem_range.mpr (by omega : m - 1 < n)) hf
    rw [hp] at bad
    norm_num at bad
  · have hw := Complex.isPrimitiveRoot_exp m hm.ne'
    have he := transfer_product hm hprim hw n bad
    have hgt := principal_product_norm hn3 (lt_of_not_ge hmn)
    rw [he] at hgt
    simp at hgt

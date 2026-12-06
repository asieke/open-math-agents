import OMAStatements.S_arxiv_2101_01674

-- Strategy.  Put z = exp(r pi i / p), a primitive 2p-th root of unity with z^p = -1,
-- and u1 = z^(j+l), u2 = z^j / z^l.  The summand is (u1^m + u1^(-m)) - (u2^m + u2^(-m)).
-- For any u with u^(2p) = 1 the symmetric sum over 1 <= m <= p-1 of u^m + u^(-m) is the
-- full period sum minus the terms m = 0 and m = p, that is 2p[u = 1] - 1 - u^p.
-- The parity restriction is handled by the indicator (1 + (-1)^s (-1)^m) / 2, which
-- replaces u by -u.  Altogether
--   T(p, j, l, s) = (-1)^s p [j + l = p] - p [j = l],
-- and the seven cases of the lemma are read off from this single formula.

open Finset

namespace OMA2101

-- Full period geometric sum of a 2p-th root of unity.
theorem full_sum (p : ℕ) (u : ℂ) (hu : u ^ (2 * p) = 1) :
    ∑ m ∈ range (2 * p), u ^ m = if u = 1 then (2 * p : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have h1 := mul_geom_sum u (2 * p)
    rw [hu, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h)

-- The symmetric sum over 1 <= m <= p - 1.
theorem D_sum (p : ℕ) (hp : 2 ≤ p) (u : ℂ) (hu : u ^ (2 * p) = 1) :
    ∑ m ∈ Icc 1 (p - 1), (u ^ m + u⁻¹ ^ m) =
      (if u = 1 then (2 * p : ℂ) else 0) - 1 - u ^ p := by
  have hIcc : Icc 1 (p - 1) = Ico 1 p := by
    ext m
    simp only [mem_Icc, mem_Ico]
    omega
  have hfull := full_sum p u hu
  rw [two_mul, sum_range_add] at hfull
  have h1 : ∑ m ∈ range p, u ^ m = 1 + ∑ m ∈ Icc 1 (p - 1), u ^ m := by
    rw [hIcc, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  have h2 : ∑ m ∈ range p, u ^ (p + m) = u ^ p + ∑ m ∈ Icc 1 (p - 1), u ^ (p + m) := by
    rw [hIcc, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  have h3 : ∑ m ∈ Icc 1 (p - 1), u⁻¹ ^ m = ∑ m ∈ Icc 1 (p - 1), u ^ (p + m) := by
    refine sum_nbij' (fun m => p - m) (fun m => p - m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_Icc] at hm ⊢
      omega
    · intro m hm
      simp only [mem_Icc] at hm ⊢
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      show p - (p - m) = m
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      show p - (p - m) = m
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      have hm' : p + (p - m) + m = 2 * p := by omega
      have h4 : u ^ (p + (p - m)) * u ^ m = 1 := by
        rw [← pow_add, hm', hu]
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_left h4
  rw [sum_add_distrib, h3]
  rw [h1, h2] at hfull
  linear_combination hfull

-- The symmetric sum over 1 <= m <= p - 1 restricted to a parity class.
theorem H_sum (p s : ℕ) (hp : 2 ≤ p) (hs : s ≤ 1) (u : ℂ) (hu : u ^ (2 * p) = 1) :
    ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), (u ^ m + u⁻¹ ^ m) =
      ((if u = 1 then (2 * p : ℂ) else 0) - 1 - u ^ p +
        (-1) ^ s * ((if u = -1 then (2 * p : ℂ) else 0) - 1 - (-1) ^ p * u ^ p)) / 2 := by
  have hu' : (-u) ^ (2 * p) = 1 := by
    rw [Even.neg_pow (even_two_mul p), hu]
  have key : ∀ m : ℕ, (if m % 2 = s then (u ^ m + u⁻¹ ^ m) else 0) =
      ((u ^ m + u⁻¹ ^ m) + (-1) ^ s * ((-u) ^ m + (-u)⁻¹ ^ m)) / 2 := by
    intro m
    rw [inv_neg, neg_pow u m, neg_pow u⁻¹ m]
    rcases Nat.even_or_odd m with hm | hm
    · have hm2 : m % 2 = 0 := Nat.even_iff.mp hm
      rw [hm.neg_one_pow]
      interval_cases s
      · rw [if_pos hm2]; ring
      · rw [if_neg (by omega)]; ring
    · have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
      rw [hm.neg_one_pow]
      interval_cases s
      · rw [if_neg (by omega)]; ring
      · rw [if_pos hm2]; ring
  rw [sum_filter, sum_congr rfl (fun m _ => key m), ← sum_div, sum_add_distrib, ← mul_sum,
    D_sum p hp u hu, D_sum p hp (-u) hu', neg_pow u p]
  have hiff : (-u = 1) ↔ (u = -1) := neg_eq_iff_eq_neg
  simp only [hiff]

-- The single closed form covering all seven cases.
theorem uniform (p r j l s : ℕ) (hp : 2 ≤ p) (hr : Odd r) (hc : Nat.Coprime r p)
    (hj1 : 1 ≤ j) (hj : j ≤ p - 1) (hl1 : 1 ≤ l) (hl : l ≤ p - 1) (hs : s ≤ 1) :
    OMA.S_arxiv_2101_01674.Tsum p r j l s =
      (if j + l = p then (-1 : ℂ) ^ s * p else 0) - (if j = l then (p : ℂ) else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  set ζ : ℂ := Complex.exp ((r : ℂ) * Real.pi / p * Complex.I) with hζ
  -- ζ is a primitive 2p-th root of unity
  have hprim : IsPrimitiveRoot ζ (2 * p) := by
    have hc2 : Nat.Coprime r (2 * p) := by
      refine Nat.Coprime.mul_right ?_ hc
      exact Nat.coprime_two_right.mpr hr
    have h := Complex.isPrimitiveRoot_exp_of_coprime r (2 * p) (by omega) hc2
    have heq : (2 * Real.pi * Complex.I * ((r : ℂ) / ((2 * p : ℕ) : ℂ))) =
        (r : ℂ) * Real.pi / p * Complex.I := by
      push_cast
      field_simp
    rw [heq] at h
    exact h
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ2p : ζ ^ (2 * p) = 1 := hprim.pow_eq_one
  have hζp : ζ ^ p = -1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have heq : (p : ℂ) * ((r : ℂ) * Real.pi / p * Complex.I) = (r : ℂ) * (Real.pi * Complex.I) := by
      field_simp
    rw [heq, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hr.neg_one_pow]
  set u1 : ℂ := ζ ^ (j + l) with hu1
  set u2 : ℂ := ζ ^ j * (ζ ^ l)⁻¹ with hu2
  have ha : ∀ k : ℕ, (ζ ^ k) ^ (2 * p) = 1 := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hζ2p, one_pow]
  have hb : ∀ k : ℕ, (ζ ^ k) ^ p = (-1) ^ k := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hζp]
  have hu1' : u1 ^ (2 * p) = 1 := by
    rw [hu1, ha]
  have hu2' : u2 ^ (2 * p) = 1 := by
    rw [hu2, mul_pow, inv_pow, ha, ha, inv_one, mul_one]
  have hu1p : u1 ^ p = (-1) ^ (j + l) := by
    rw [hu1, hb]
  have hu2p : u2 ^ p = (-1) ^ (j + l) := by
    have h5 : ((-1 : ℂ) ^ l)⁻¹ = (-1) ^ l := by
      rw [← inv_pow]; norm_num
    rw [hu2, mul_pow, inv_pow, hb, hb, h5, pow_add]
  have hl0 : ζ ^ l ≠ 0 := pow_ne_zero _ hζ0
  have hu1_one : u1 ≠ 1 := by
    intro h
    rw [hu1, hprim.pow_eq_one_iff_dvd] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hu1_neg : u1 = -1 ↔ j + l = p := by
    constructor
    · intro h
      rw [hu1, ← hζp] at h
      exact hprim.pow_inj (by omega) (by omega) h
    · intro h
      rw [hu1, h, hζp]
  have hu2_one : u2 = 1 ↔ j = l := by
    constructor
    · intro h
      rw [hu2, mul_inv_eq_one₀ hl0] at h
      exact hprim.pow_inj (by omega) (by omega) h
    · intro h
      rw [hu2, h, mul_inv_cancel₀ hl0]
  have hu2_neg : u2 ≠ -1 := by
    intro h
    rw [hu2, mul_inv_eq_iff_eq_mul₀ hl0, ← hζp, ← pow_add] at h
    have := hprim.pow_inj (by omega) (by omega) h
    omega
  -- rewrite the terms
  have hterm : ∀ m : ℕ,
      (Complex.exp (((j : ℂ) + l) * m * r * Real.pi / p * Complex.I) -
        Complex.exp (((j : ℂ) - l) * m * r * Real.pi / p * Complex.I) -
        Complex.exp ((-(j : ℂ) + l) * m * r * Real.pi / p * Complex.I) +
        Complex.exp ((-(j : ℂ) - l) * m * r * Real.pi / p * Complex.I)) =
      (u1 ^ m + u1⁻¹ ^ m) - (u2 ^ m + u2⁻¹ ^ m) := by
    intro m
    have e1 : Complex.exp (((j : ℂ) + l) * m * r * Real.pi / p * Complex.I) = u1 ^ m := by
      rw [hu1, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e4 : Complex.exp ((-(j : ℂ) - l) * m * r * Real.pi / p * Complex.I) = u1⁻¹ ^ m := by
      rw [hu1, hζ, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (((j : ℂ) - l) * m * r * Real.pi / p * Complex.I) = u2 ^ m := by
      rw [hu2, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      ring
    have e3 : Complex.exp ((-(j : ℂ) + l) * m * r * Real.pi / p * Complex.I) = u2⁻¹ ^ m := by
      rw [hu2, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [e1, e2, e3, e4]
    ring
  unfold OMA.S_arxiv_2101_01674.Tsum
  rw [sum_congr rfl (fun m _ => hterm m), sum_sub_distrib, H_sum p s hp hs u1 hu1',
    H_sum p s hp hs u2 hu2', hu1p, hu2p]
  simp only [hu1_one, hu2_neg, hu1_neg, hu2_one, if_false]
  split_ifs <;> ring

end OMA2101

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hc hj1 hj hl1 hl hs
  have hU := OMA2101.uniform p r j l s hp hr hc hj1 hj hl1 hl hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hne _
    rw [hU, if_neg hne, sub_zero]
  · intro hpo hne hev
    have h1 : j + l ≠ p := by
      intro h
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr hpo) hev
    rw [hU, if_neg hne, if_neg h1, sub_zero]
  · intro hpo he
    have h1 : j + l ≠ p := by
      intro h
      obtain ⟨k, hk⟩ := hpo
      omega
    rw [hU, if_pos he, if_neg h1, zero_sub]
  · intro hpe hne hod
    have h1 : j + l ≠ p := by
      intro h
      rw [h] at hod
      exact (Nat.not_even_iff_odd.mpr hod) hpe
    rw [hU, if_neg hne, if_neg h1, sub_zero]
  · intro _ hne _
    rw [hU, if_neg hne, sub_zero]
  · intro _ he hs0
    rw [hU, if_pos he, hs0]
    by_cases h1 : j + l = p
    · rw [if_pos h1, if_pos h1]; simp
    · rw [if_neg h1, if_neg h1]; simp
  · intro _ he hs1
    rw [hU, if_pos he, hs1]
    by_cases h1 : j + l = p
    · rw [if_pos h1, if_pos h1]; ring
    · rw [if_neg h1, if_neg h1]; simp

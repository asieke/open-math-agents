import OMAStatements.S_mo_312514
import Mathlib

namespace OMA.S_mo_312514

open Polynomial
variable {K : Type} [Field K]


lemma geom_poly {K : Type} [Field K] (P Q : K[X]) (n : ℕ) (r : K) (h : P.eval r = Q.eval r) :
    ∃ V : K[X], P^n - Q^n = (P - Q) * V ∧ V.eval r = n * (Q.eval r)^(n-1) := by
  refine ⟨∑ i ∈ Finset.range n, P^i * Q^(n-1-i), ?_, ?_⟩
  · rw [mul_comm, geom_sum₂_mul]
  · rw [eval_finsetSum]
    have : ∀ i ∈ Finset.range n, (P^i * Q^(n-1-i)).eval r = (Q.eval r)^(n-1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [eval_mul, eval_pow, eval_pow, h, ← pow_add]
      congr 1; omega
    rw [Finset.sum_congr rfl this]
    simp

lemma simple_factor {K : Type} [Field K] (p : K[X]) (r : K) (h0 : p.eval r = 0)
    (h1 : (derivative p).eval r ≠ 0) : ∃ U : K[X], p = (X - C r) * U ∧ U.eval r ≠ 0 := by
  have h := mul_divByMonic_eq_iff_isRoot.mpr h0
  refine ⟨p /ₘ (X - C r), h.symm, ?_⟩
  rw [← h] at h1
  simpa [derivative_mul] using h1

theorem main_proof : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (n : ℕ), 5 ≤ n →
    (∀ η : K, η^n = 1 → ∃ Q : K[X], (X-C η)*Q = X^n-1 ∧ Q.eval η ≠ 0) ∧
    (∃ a d c b : K, a^n = 1 ∧ d^n = 1 ∧ c^n = 1 ∧
      a ≠ 1 ∧ d ≠ 1 ∧ c ≠ 1 ∧ d ≠ a ∧ c ≠ a ∧ c ≠ d ∧ b^n = coord a d) ∧
    (∀ a d c b : K, a^n = 1 → d^n = 1 → c^n = 1 →
      a ≠ 1 → d ≠ 1 → c ≠ 1 → d ≠ a → c ≠ a → c ≠ d →
      b^n = coord a d → parshin n a b d) := by
  intro K _ _ _ _ n hn
  have hn0 : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnpos : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    have hη0 : η ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hη; exact zero_ne_one hη
    obtain ⟨V, hV, hVe⟩ := geom_poly X (C η) n η (by simp)
    refine ⟨V, ?_, ?_⟩
    · rw [← hV, ← C_pow, hη, C_1]
    · rw [hVe, eval_C]; exact mul_ne_zero hn0 (pow_ne_zero _ hη0)
  · have : NeZero (n : K) := ⟨hn0⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic n K)
      (degree_cyclotomic_pos n K hnpos).ne.symm
    have hζ : IsPrimitiveRoot z n := isRoot_cyclotomic_iff.mp hz
    have hne : ∀ i j : ℕ, i < n → j < n → i ≠ j → z^i ≠ z^j := fun i j hi hj hij h =>
      hij (hζ.pow_inj hi hj h)
    have h1 : ∀ l, 0 < l → l < n → z^l ≠ 1 := fun l h0 hl => hζ.pow_ne_one_of_pos_of_lt (by omega) hl
    have hpow : ∀ l, (z^l)^n = 1 := fun l => by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (coord (z^1) (z^2)) hnpos
    refine ⟨z^1, z^2, z^3, b, hpow 1, hpow 2, hpow 3, h1 1 (by omega) (by omega),
      h1 2 (by omega) (by omega), h1 3 (by omega) (by omega),
      hne 2 1 (by omega) (by omega) (by omega), hne 3 1 (by omega) (by omega) (by omega),
      hne 3 2 (by omega) (by omega) (by omega), hb⟩
  · intro a d c b ha hd hc ha1 hd1 hc1 hda hca hcd hb
    have hd1' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
    have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have ha1' : (1:K) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), coord, eq_comm, div_eq_zero_iff] at hb
      rcases hb with h | h
      · exact hda (sub_eq_zero.mp h)
      · exact hd1' h
    have hbn : b^n = coord a d := hb
    -- solving coord equations
    have solve : ∀ e x : K, e^n = 1 → e ≠ 1 → coord a e * (x - 1) = x - a → x = e := by
      intro e x _ he1 h
      have he1' : e - 1 ≠ 0 := sub_ne_zero.mpr he1
      rw [coord, div_mul_eq_mul_div, div_eq_iff he1'] at h
      have : (x - e) * (1 - a) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' ha1'
    have yzero : ∀ x y : K, x^n + y^n = 1 → x^n = 1 → y = 0 := by
      intro x y hxy hx
      rw [hx, add_eq_left] at hxy
      exact pow_eq_zero_iff (by omega) |>.mp hxy
    unfold parshin
    intro H
    have hH : H = (X^n + C b)^n := rfl
    have hderiv : ∀ r : K, (derivative H).eval r = n * (r^n + b)^(n-1) * (n * r^(n-1)) := by
      intro r; rw [hH]; simp [derivative_pow]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨n, ?_, Or.inr ⟨rfl, Or.inr ?_⟩, ?_⟩
        · obtain ⟨V, hV, hVe⟩ := geom_poly (X^n + C b) (C b) n 0 (by simp [zero_pow (by omega : n ≠ 0)])
          refine ⟨V, ?_, ?_⟩
          · have : H.eval 0 = b^n := by rw [hH]; simp [zero_pow (by omega : n ≠ 0)]
            rw [this, C_pow, hH, hV]; simp
          · rw [hVe, eval_C]; exact mul_ne_zero hn0 (pow_ne_zero _ hb0)
        · rw [hH]; simp [zero_pow (by omega : n ≠ 0), hbn]
        · intro x y hxy hx
          have h0 : H.eval 0 = coord a d := by rw [hH]; simp [zero_pow (by omega : n ≠ 0), hbn]
          rw [h0] at hx
          have hxd := solve d x hd hd1 hx
          have := yzero x y hxy (by rw [hxd, hd])
          simp [this, Nat.div_self hnpos]
      by_cases hrb : r^n + b = 0
      · refine ⟨n, ?_, Or.inr ⟨rfl, Or.inl ?_⟩, ?_⟩
        · obtain ⟨V, hV, hVe⟩ := geom_poly X (C r) n r (by simp)
          refine ⟨V^n, ?_, ?_⟩
          · have e1 : H.eval r = 0 := by rw [hH]; simp [hrb, zero_pow (by omega : n ≠ 0)]
            have e2 : (X^n + C b : K[X]) = X^n - (C r)^n := by
              rw [← C_pow, show b = -r^n by linear_combination hrb, C_neg, sub_eq_add_neg]
            rw [e1, C_0, sub_zero, hH, e2, hV, mul_pow]
          · rw [eval_pow, hVe, eval_C]
            exact pow_ne_zero _ (mul_ne_zero hn0 (pow_ne_zero _ hr0))
        · rw [hH]; simp [hrb, zero_pow (by omega : n ≠ 0)]
        · intro x y hxy hx
          have e1 : H.eval r = 0 := by rw [hH]; simp [hrb, zero_pow (by omega : n ≠ 0)]
          rw [e1, zero_mul, eq_comm, sub_eq_zero] at hx
          have := yzero x y hxy (by rw [hx, ha])
          simp [this, Nat.div_self hnpos]
      · refine ⟨1, ?_, Or.inl rfl, fun _ _ _ _ => by simp⟩
        obtain ⟨U, hU, hUe⟩ := simple_factor (H - C (H.eval r)) r (by simp) (by
          rw [derivative_sub, derivative_C, sub_zero, hderiv]
          exact mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ hrb))
            (mul_ne_zero hn0 (pow_ne_zero _ hr0)))
        exact ⟨U, by rw [pow_one]; exact hU, hUe⟩
    · intro s t hst
      intro N D
      have hN : N = (s^n + b*t^n)^n := rfl
      have hD : D = t^(n*n) := rfl
      refine ⟨?_, ?_⟩
      · by_cases ht : t = 0
        · left
          have hs : s ≠ 0 := hst.resolve_right (by simpa using ht)
          rw [hN, ht, zero_pow (by omega : n ≠ 0), mul_zero, add_zero]
          exact pow_ne_zero _ (pow_ne_zero _ hs)
        · right; rw [hD]; exact pow_ne_zero _ ht
      · intro x y hxy h
        constructor
        · intro ht
          have hs : s ≠ 0 := hst.resolve_right (by simpa using ht)
          rw [hN, hD, ht] at h
          rw [zero_pow (by omega : n ≠ 0), mul_zero, add_zero,
            zero_pow (by positivity : n * n ≠ 0), zero_mul, mul_eq_zero] at h
          have hx1 : x = 1 := by
            rcases h with h | h
            · exact absurd h (pow_ne_zero _ (pow_ne_zero _ hs))
            · exact sub_eq_zero.mp h
          exact ⟨hx1, yzero x y hxy (by rw [hx1, one_pow])⟩
        · rintro ⟨hx1, -⟩
          rw [hx1, sub_self, mul_zero, eq_comm, mul_eq_zero] at h
          rcases h with h | h
          · rw [hD] at h; exact pow_eq_zero_iff (by positivity) |>.mp h
          · exact absurd (sub_eq_zero.mp h) (Ne.symm ha1)
    · simp [zero_pow (by omega : n ≠ 0)]
    · rw [Nat.gcd_mul_left_left]; exact Nat.mul_div_cancel _ hnpos
    · -- simple root over coord a c
      set h := coord a c with hh
      have hh1 : h - 1 = (1 - a) / (c - 1) := by
        rw [hh, coord]; field_simp; ring
      have hha : h - a = c * ((1 - a) / (c - 1)) := by
        rw [hh, coord]; field_simp; ring
      have hhd : h ≠ b^n := by
        rw [hbn]; intro e
        have : coord a d * (c - 1) = c - a := by
          rw [← e, hh, coord, div_mul_cancel₀ _ hc1']
        exact hcd (solve d c hd hd1 this)
      have hh0 : h ≠ 0 := by
        rw [hh, coord]; exact div_ne_zero (sub_ne_zero.mpr hca) hc1'
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq h hnpos
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w - b) hnpos
      have hrb : r^n + b = w := by rw [hr]; ring
      have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hw; exact hh0 hw.symm
      have hr0 : r ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega), zero_add] at hrb
        exact hhd (by rw [← hw, hrb])
      have hHr : H.eval r = h := by rw [hH]; simp [hrb, hw]
      refine ⟨r, simple_factor _ r ?_ ?_⟩
      · simp [hHr]
        rw [hha, mul_pow, hc, one_mul, hh1, sub_self]
      · simp only [derivative_sub, derivative_pow, derivative_one, derivative_C, eval_sub,
          eval_mul, eval_pow, eval_C, eval_one, sub_zero, hHr]
        rw [hderiv, hha, hh1]
        have hq : (1 - a) / (c - 1) ≠ 0 := div_ne_zero ha1' hc1'
        have hcn1 : c^(n-1) ≠ 1 := by
          intro e
          have : c^n = c^(n-1) * c := by rw [← pow_succ]; congr 1; omega
          rw [hc, e, one_mul] at this; exact hc1 this.symm
        have key : (n:K) * ((1 - a) / (c - 1)) ^ (n - 1) * (n * (r ^ n + b) ^ (n - 1) * (n * r ^ (n - 1)))
            - (n:K) * (c * ((1 - a) / (c - 1))) ^ (n - 1) * (n * (r ^ n + b) ^ (n - 1) * (n * r ^ (n - 1)))
            = (n:K) * ((1 - a) / (c - 1)) ^ (n - 1) * (n * (r ^ n + b) ^ (n - 1) * (n * r ^ (n - 1)))
              * (1 - c^(n-1)) := by rw [mul_pow]; ring
        rw [key]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ hq))
          (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ (by rw [hrb]; exact hw0)))
            (mul_ne_zero hn0 (pow_ne_zero _ hr0)))) (sub_ne_zero.mpr (Ne.symm hcn1))

end OMA.S_mo_312514

theorem OMA.solution : type_of% @OMA.S_mo_312514.main := OMA.S_mo_312514.main_proof

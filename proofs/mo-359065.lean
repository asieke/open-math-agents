import OMAStatements.S_mo_359065

open Filter
open scoped Topology BigOperators

namespace OMA.Mo359065

open OMA.S_mo_359065

def scaledWeight (p k : ℕ) : ℕ :=
  p.choose k * p.descFactorial k * 2 ^ k * p ^ (p - k)

lemma cast_scaledWeight {p k : ℕ} (hk : k ≤ p) :
    (scaledWeight p k : ℝ) = (2 : ℝ) ^ p * weight p p k (1 / 2) 0 := by
  have hpow : (2 : ℝ) ^ p = 2 ^ k * 2 ^ (p - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  unfold scaledWeight weight
  simp only [if_pos hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_zero,
    show (1 - (1 : ℝ) / 2) / (1 / 2) = 1 by norm_num, one_pow, mul_one]
  rw [show (p : ℝ) * (1 / 2) = p / 2 by ring, div_pow, hpow]
  field_simp

lemma cube_dvd_scaledWeight {p k : ℕ} (hp : p.Prime) (hp3 : 2 < p) (hk : k < p) :
    p ^ 3 ∣ scaledWeight p k := by
  by_cases hzero : k = 0
  · subst k
    simpa [scaledWeight] using pow_dvd_pow p (show 3 ≤ p by omega)
  · have hchoose : p ∣ p.choose k := hp.dvd_choose_self hzero hk
    have hdesc : p ∣ p.descFactorial k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      cases p with
      | zero => simp
      | succ a => rw [Nat.succ_descFactorial_succ]; exact dvd_mul_right _ _
    have hpow : p ∣ p ^ (p - k) := dvd_pow_self p (Nat.sub_ne_zero_of_lt hk)
    have hprod : p * p * p ∣ p.choose k * p.descFactorial k * (2 ^ k * p ^ (p - k)) :=
      mul_dvd_mul (mul_dvd_mul hchoose hdesc) (dvd_mul_of_dvd_right hpow _)
    simpa only [scaledWeight, pow_succ, pow_zero, one_mul, mul_assoc] using hprod

lemma cube_not_dvd_last {p : ℕ} (hp : p.Prime) (hp3 : 2 < p) :
    ¬ p ^ 3 ∣ p * scaledWeight p p := by
  have hfact : p.factorial = p * (p - 1).factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using Nat.factorial_succ (p - 1)
  intro hdvd
  simp only [scaledWeight, Nat.choose_self, Nat.descFactorial_self, one_mul, Nat.sub_self,
    pow_zero, mul_one, hfact] at hdvd
  have hcancel : p ^ 2 * p ∣ p ^ 2 * ((p - 1).factorial * 2 ^ p) := by
    convert hdvd using 1 <;> ring
  have hprod := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hcancel
  rcases hp.dvd_mul.mp hprod with h | h
  · have hle := hp.dvd_factorial.mp h
    omega
  · exact (not_le_of_gt hp3) (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h))

lemma mean_ne_half_at_prime {p : ℕ} (hp : p.Prime) (hp3 : 2 < p) :
    mean p p (1 / 2) 0 ≠ (p : ℝ) / 2 := by
  intro hmean
  let w : ℕ → ℝ := fun k => weight p p k (1 / 2) 0
  have hnonneg (k : ℕ) (hk : k ∈ Finset.range (p + 1)) : 0 ≤ w k := by
    have hkp : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [w, weight, if_pos hkp, add_zero,
      show (1 - (1 : ℝ) / 2) / (1 / 2) = 1 by norm_num, one_pow, mul_one]
    positivity
  have hpos : 0 < ∑ k ∈ Finset.range (p + 1), w k := by
    apply Finset.sum_pos' hnonneg
    refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos p), ?_⟩
    simp only [w, weight, if_pos (Nat.zero_le p), Nat.choose_zero_right,
      Nat.descFactorial_zero, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_zero]
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have hnum : (∑ k ∈ Finset.range (p + 1), (k : ℝ) * w k) =
      (p : ℝ) / 2 * ∑ k ∈ Finset.range (p + 1), w k :=
    (div_eq_iff hpos.ne').mp hmean
  let f : ℕ → ℤ := fun k => (2 * (k : ℤ) - (p : ℤ)) * (scaledWeight p k : ℤ)
  have hf (k : ℕ) (hk : k ∈ Finset.range (p + 1)) :
      (f k : ℝ) = (2 : ℝ) ^ p * ((2 * (k : ℝ) - (p : ℝ)) * w k) := by
    dsimp [f, w]
    push_cast
    rw [cast_scaledWeight (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    ring
  have hsumR : ((∑ k ∈ Finset.range (p + 1), f k : ℤ) : ℝ) = 0 := by
    rw [Int.cast_sum]
    calc
      _ = ∑ k ∈ Finset.range (p + 1), (2 : ℝ) ^ p * ((2 * (k : ℝ) - (p : ℝ)) * w k) :=
        Finset.sum_congr rfl hf
      _ = (2 : ℝ) ^ p * (2 * (∑ k ∈ Finset.range (p + 1), (k : ℝ) * w k) -
          (p : ℝ) * ∑ k ∈ Finset.range (p + 1), w k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hnum]; ring
  have hsum : ∑ k ∈ Finset.range (p + 1), f k = 0 := by exact_mod_cast hsumR
  rw [Finset.sum_range_succ] at hsum
  have hdiv : (p : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range p, f k := by
    apply Finset.dvd_sum
    intro k hk
    have h : (p : ℤ) ^ 3 ∣ (scaledWeight p k : ℤ) := by
      exact_mod_cast cube_dvd_scaledWeight hp hp3 (Finset.mem_range.mp hk)
    exact dvd_mul_of_dvd_right h _
  have hlast : (p : ℤ) ^ 3 ∣ f p := by
    rw [show f p = -(∑ k ∈ Finset.range p, f k) by linarith only [hsum]]
    exact dvd_neg.mpr hdiv
  have hfself : f p = ((p * scaledWeight p p : ℕ) : ℤ) := by
    dsimp [f]
    ring
  rw [hfself] at hlast
  exact cube_not_dvd_last hp hp3 (by exact_mod_cast hlast)

end OMA.Mo359065

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro h
  have hevent : ∀ᶠ n : ℕ in atTop, (1 : ℝ) = (n : ℝ) / n := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact (div_self hnR).symm
  obtain ⟨C, _, hb⟩ := h (1 / 2) (by norm_num) (by norm_num) (fun _ => 0) (fun n => n)
    (fun _ => by norm_num) tendsto_const_nhds (tendsto_const_nhds.congr' hevent)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have hp3 : 2 < p := lt_of_lt_of_le (by norm_num) ((le_max_right N 3).trans hpN)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbnd := hN p ((le_max_left N 3).trans hpN)
  change |OMA.S_mo_359065.mean p p (1 / 2) 0 / (p : ℝ) - (1 - 1 / 2)| ≤
    C * (|(p : ℝ) / p - 1| + |(0 : ℝ)|) at hbnd
  simp only [div_self hpR, sub_self, abs_zero, add_zero, mul_zero] at hbnd
  have heq := abs_eq_zero.mp (le_antisymm hbnd (abs_nonneg _))
  have hmean := (div_eq_iff hpR).mp (sub_eq_zero.mp heq)
  apply OMA.Mo359065.mean_ne_half_at_prime hp hp3
  rw [hmean]
  ring

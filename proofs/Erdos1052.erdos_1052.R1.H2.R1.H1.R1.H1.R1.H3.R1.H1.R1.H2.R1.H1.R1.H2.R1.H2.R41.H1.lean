import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R41

/-! A bound for the product of the unitary divisor ratios of prime powers. -/

namespace FreiBound

open OMA.R_Erdos1052_erdos_1052_R1

def weight (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

lemma weight_one_le (q : ℕ) : 1 ≤ weight q := by
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

lemma weight_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight y ≤ weight x := by
  unfold weight
  linarith only [inv_anti₀ (by exact_mod_cast hx : (0 : ℚ) < x) (by exact_mod_cast hxy : (x : ℚ) ≤ y)]

def envelope : ℕ → ℚ
  | 0 => 1
  | k + 1 => envelope k * weight (6 * k + 7)

lemma envelope_pos (k : ℕ) : 0 < envelope k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact mul_pos ih (lt_of_lt_of_le zero_lt_one (weight_one_le _))

lemma envelope_mono : Monotone envelope := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_right (envelope_pos k).le (weight_one_le _)

-- When inserting a new maximum j, all previous indices lie in range j.
lemma odd_product_bound (s : Finset ℕ) :
    (∏ j ∈ s, weight (6 * j + 7)) ≤ envelope s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [envelope]
  | insert j s hj ih =>
    have hj' : j ∉ s := fun h => (hj j h).false
    have hc : s.card ≤ j := by
      simpa using Finset.card_le_card (show s ⊆ Finset.range j from
        fun i hi => Finset.mem_range.mpr (hj i hi))
    rw [Finset.prod_insert hj', Finset.card_insert_of_notMem hj', envelope, mul_comm (weight _)]
    exact mul_le_mul ih (weight_anti (by omega) (by omega))
      (le_trans zero_le_one (weight_one_le _)) (envelope_pos _).le

-- Up to exponent 8 there are at most 9 odd factors. From exponent 9 on,
-- the factor at 2 is small enough to allow all 49 odd factors at once.
lemma small_exponents : weight (2 ^ 2) * envelope 9 < 2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma large_exponents : weight (2 ^ 9) * envelope 49 < 2 := by decide +kernel

lemma abundance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, weight (p ^ n.factorization p)) = 2 := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  have hnum : (∏ p ∈ n.primeFactors, ((1 : ℚ) + ↑(p ^ n.factorization p : ℕ))) = 2 * n := by
    exact_mod_cast prod_eq_two_mul h
  have hden : (∏ p ∈ n.primeFactors, (↑(p ^ n.factorization p : ℕ) : ℚ)) = n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  have hr (p : ℕ) (hp : p ∈ n.primeFactors) :
      weight (p ^ n.factorization p) = (1 + ↑(p ^ n.factorization p : ℕ)) /
        (↑(p ^ n.factorization p : ℕ) : ℚ) := by
    have hq : (↑(p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
    unfold weight
    field_simp
    ring
  rw [Finset.prod_congr rfl hr, Finset.prod_div_distrib, hnum, hden]
  field_simp

lemma residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : p ^ n.factorization p ∣ n := by
    exact (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hp) |>.trans
      (dvd_of_eq (prod_primeFactors_pow_self h.2.ne'))
  have hs : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
  have hnq : ¬3 ∣ p ^ n.factorization p := fun hh => h3 (hh.trans hd)
  have hns : ¬3 ∣ 1 + p ^ n.factorization p := by
    intro hh
    have := hh.trans hs
    omega
  omega

lemma positive_exponent {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

lemma product_away_from_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p)) ≤
      envelope (padicValNat 2 n + 1) := by
  let P := n.primeFactors.erase 2
  let index := fun p : ℕ => p ^ n.factorization p / 6 - 1
  have shape (p : ℕ) (hp : p ∈ P) : p ^ n.factorization p = 6 * index p + 7 := by
    have hmem := Finset.mem_of_mem_erase hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hodd := (hprime.odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow (n := n.factorization p)
    have hgt := one_lt_pow₀ hprime.one_lt (positive_exponent hmem).ne'
    have hm₂ := (Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 2 ∣ 6)).trans
      (Nat.odd_iff.mp hodd)
    have hm₃ := (Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 3 ∣ 6)).trans
      (residue h h3 hmem)
    dsimp [index]
    omega
  have hi : Set.InjOn index P := by
    intro p hp q hq heq
    have he : p ^ n.factorization p = q ^ n.factorization q := by
      rw [shape p hp, shape q hq, heq]
    have hpm := Finset.mem_of_mem_erase hp
    have hqm := Finset.mem_of_mem_erase hq
    simpa only [(Nat.prime_of_mem_primeFactors hpm).pow_minFac (positive_exponent hpm).ne',
      (Nat.prime_of_mem_primeFactors hqm).pow_minFac (positive_exponent hqm).ne']
      using congrArg Nat.minFac he
  calc
    (∏ p ∈ P, weight (p ^ n.factorization p)) =
        ∏ j ∈ P.image index, weight (6 * j + 7) := by
      rw [Finset.prod_image hi]
      exact Finset.prod_congr rfl fun p hp => congrArg weight (shape p hp)
    _ ≤ envelope (P.image index).card := odd_product_bound _
    _ ≤ envelope (padicValNat 2 n + 1) := by
      apply envelope_mono
      rw [Finset.card_image_of_injOn hi]
      simpa only [Finset.filter_ne'] using card_odd_primeFactors_le h

lemma even_of_residue {a : ℕ} (hr : 2 ^ a % 3 = 1) : Even a := by
  rcases Nat.even_or_odd a with he | ⟨k, rfl⟩
  · exact he
  · have h4 : 2 ^ (2 * k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    rw [pow_succ, Nat.mul_mod, h4] at hr
    norm_num at hr

lemma finite_bound {a : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 48) :
    weight (2 ^ a) * envelope (a + 1) < 2 := by
  by_cases hsmall : a ≤ 8
  · apply lt_of_le_of_lt _ small_exponents
    exact mul_le_mul (weight_anti (by decide) (Nat.pow_le_pow_right (by decide) ha))
      (envelope_mono (by omega)) (envelope_pos _).le (zero_le_one.trans (weight_one_le _))
  · apply lt_of_le_of_lt _ large_exponents
    exact mul_le_mul (weight_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      (envelope_mono (by omega)) (envelope_pos _).le (zero_le_one.trans (weight_one_le _))

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R41.H1 := by
  intro n h h3
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, h.2.ne'⟩
  have hf := Nat.factorization_def n Nat.prime_two
  have hr := residue h h3 hm
  rw [hf] at hr
  have he := even_of_residue hr
  refine ⟨he, ?_, fun _ hp _ => residue h h3 hp⟩
  by_contra hsmall
  have hpos := positive_exponent hm
  rw [hf] at hpos
  obtain ⟨k, hk⟩ := he
  have hbound := finite_bound (a := padicValNat 2 n) (by omega) (by omega)
  have hfull := abundance h
  rw [← Finset.mul_prod_erase _ _ hm] at hfull
  change weight (2 ^ n.factorization 2) *
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p)) = 2 at hfull
  rw [hf] at hfull
  have hle := mul_le_mul_of_nonneg_left (product_away_from_two h h3)
    (zero_le_one.trans (weight_one_le (2 ^ padicValNat 2 n)))
  linarith only [hfull, hle, hbound]

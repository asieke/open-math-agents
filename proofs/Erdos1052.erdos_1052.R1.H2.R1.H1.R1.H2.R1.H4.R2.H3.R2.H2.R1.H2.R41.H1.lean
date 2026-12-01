import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41

/-! Bounds for the unitary divisor product when three does not divide the number. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OddPowerEstimate

def gain (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

def bound (b : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => gain b * bound (b + 6) k

lemma one_le_gain (q : ℕ) : 1 ≤ gain q := by
  exact le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))

lemma gain_anti {b q : ℕ} (hb : 0 < b) (h : b ≤ q) : gain q ≤ gain b := by
  unfold gain
  gcongr

lemma one_le_bound (b k : ℕ) : 1 ≤ bound b k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_gain _) (ih _)

/-- Removing the least element advances the lower bound by six, since all elements
have the same residue. -/
lemma prod_le_bound (s : Finset ℕ) (b k : ℕ) (hb : 0 < b)
    (hc : s.card ≤ k) (hs : ∀ q ∈ s, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ s, gain q ≤ bound b k := by
  induction k generalizing b s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he, bound]
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa using one_le_bound b (k + 1)
    let m := s.min' h
    have hm : m ∈ s := s.min'_mem h
    obtain ⟨hbm, hm6⟩ := hs m hm
    have hrest := ih (s.erase m) (b + 6) (by omega)
      (by rw [card_erase_of_mem hm]; omega)
      (by
        intro q hq
        have hlt : m < q := lt_of_le_of_ne (s.min'_le _ (mem_of_mem_erase hq))
          (ne_of_mem_erase hq).symm
        obtain ⟨_, hq6⟩ := hs q (mem_of_mem_erase hq)
        exact ⟨by omega, hq6⟩)
    rw [← mul_prod_erase s gain hm]
    exact mul_le_mul (gain_anti hb hbm) hrest
      (prod_nonneg fun q _ => (one_le_gain q).trans' (by norm_num))
      ((one_le_gain b).trans' (by norm_num))

/- The possible even exponents below fifty are indexed by half the exponent minus one. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma small_exponents : ∀ i : Fin 24,
    gain (2 ^ (2 * (i.val + 1))) * bound 7 (2 * (i.val + 1) + 1) < 2 := by
  decide +kernel

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p :=
    fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have hq' : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have := h.trans hd
    omega
  omega

lemma odd_power_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hn0 := hn.2.ne'
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    have ho := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two
      (ne_of_mem_erase hp)
    rw [add_comm]
    exact even_iff_two_dvd.mp (ho.pow (n := n.factorization p)).add_one
  have hd' : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hd.trans (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn0)).mp hd'
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0,
    Nat.prime_two.factorization_self, Nat.add_comm] using hc

lemma gain_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, gain (p ^ n.factorization p) = 2 := by
  let f (p : ℕ) := p ^ n.factorization p
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      gain (f p) = ((1 + f p : ℕ) : ℚ) / (f p : ℚ) := by
    have hpos : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hq : (f p : ℚ) ≠ 0 := by positivity
    unfold gain
    push_cast
    field_simp
    ring
  change ∏ p ∈ n.primeFactors, gain (f p) = 2
  rw [prod_congr rfl hterm, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  dsimp only [f]
  rw [prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne']
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  push_cast
  field_simp

end OddPowerEstimate

open OddPowerEstimate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have hn0 := hn.2.ne'
  have hd := two_dvd_of_isUnitaryPerfect hn
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩
  have hpos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have heven : Even (n.factorization 2) := by
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp h
    have hr := power_mod_three hn h3 h2
    rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hr
    norm_num at hr
  refine ⟨heven, ?_, fun _ hp _ => power_mod_three hn h3 hp⟩
  by_contra! hsmall
  let f (p : ℕ) := p ^ n.factorization p
  let s := n.primeFactors.erase 2
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro p hp r hr he
    have hp' := mem_of_mem_erase hp
    have hr' := mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hr')
      (hpos hp').ne' (hpos hr').ne' he).1
  have hcard : (s.image f).card ≤ n.factorization 2 + 1 :=
    (card_image_le).trans (odd_power_count hn)
  have hs (q : ℕ) (hq : q ∈ s.image f) : 7 ≤ q ∧ q % 6 = 1 := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hp' := mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have ho : f p % 2 = 1 := Nat.odd_iff.mp ((hpp.odd_of_ne_two (ne_of_mem_erase hp)).pow)
    have hr : f p % 3 = 1 := power_mod_three hn h3 hp'
    have hgt : 1 < f p := Nat.one_lt_pow (hpos hp').ne' hpp.one_lt
    omega
  have hb := prod_le_bound (s.image f) 7 _ (by decide) hcard hs
  rw [prod_image hinj] at hb
  have hprod := gain_product hn
  rw [← mul_prod_erase _ _ h2] at hprod
  obtain ⟨t, ht⟩ := heven
  have ha := hpos h2
  let i : Fin 24 := ⟨t - 1, by omega⟩
  have hi : 2 * (i.val + 1) = n.factorization 2 := by
    dsimp [i]
    omega
  have hlt := small_exponents i
  rw [hi] at hlt
  have hub := mul_le_mul_of_nonneg_left hb
    (le_trans (by norm_num : (0 : ℚ) ≤ 1) (one_le_gain (2 ^ n.factorization 2)))
  exact (not_le_of_gt hlt) (hprod ▸ hub)

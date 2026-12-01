import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H1_R41

/-! A lower bound for the exponent of two in a unitary perfect number prime to three. -/

namespace OMA.FreiLowerBound

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := by
  exact le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (q : ℚ))

lemma ratio_le {q r : ℕ} (hq : 0 < q) (hqr : q ≤ r) : ratio r ≤ ratio q := by
  unfold ratio
  apply add_le_add_right
  apply one_div_le_one_div_of_le
  · exact_mod_cast hq
  · exact_mod_cast hqr

def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio (6 * k + 7) * bound k

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => decide
  | succ k ih => exact mul_nonneg (zero_le_one.trans (one_le_ratio _)) ih

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_left (bound_nonneg k) (one_le_ratio _)

lemma prod_le_bound (s : Finset ℕ) :
    (∏ j ∈ s, ratio (6 * j + 7)) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
    have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, bound]
    exact mul_le_mul (ratio_le (by omega) (by omega)) ih
      (Finset.prod_nonneg fun _ _ => zero_le_one.trans (one_le_ratio _))
      (zero_le_one.trans (one_le_ratio _))

lemma small_bound : ratio (2 ^ 2) * bound 10 < 2 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
lemma large_bound : ratio (2 ^ 10) * bound 49 < 2 := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def component (n p : ℕ) : ℕ := p ^ n.factorization p

lemma successor_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + component n p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun r => 1 + component n r) hp

lemma component_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : component n p % 3 = 1 := by
  have hq : ¬ 3 ∣ component n p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ 1 + component n p := by
    intro h
    have hd := h.trans (successor_dvd hn hp)
    omega
  omega

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, ratio (component n p)) = 2 := by
  have hR : (∏ p ∈ n.primeFactors, (component n p : ℚ)) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hS : (∏ p ∈ n.primeFactors, (1 + (component n p : ℚ))) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hratio (p : ℕ) (hp : p ∈ n.primeFactors) :
      ratio (component n p) = (1 + (component n p : ℚ)) / (component n p : ℚ) := by
    have hq : component n p ≠ 0 := pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hcast : (component n p : ℚ) ≠ 0 := by exact_mod_cast hq
    unfold ratio
    field_simp
    ring
  rw [Finset.prod_congr rfl hratio, Finset.prod_div_distrib, hR, hS]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  exact mul_div_cancel_right₀ _ hnq

lemma odd_product_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, ratio (component n p)) ≤
      bound (n.primeFactors.erase 2).card := by
  let s := n.primeFactors.erase 2
  let index (p : ℕ) := component n p / 6 - 1
  have hexp {p : ℕ} (hp : p ∈ s) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2)).ne'
  have hindex {p : ℕ} (hp : p ∈ s) : 6 * index p + 7 = component n p := by
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpm
    have hq : 1 < component n p := one_lt_pow₀ hprime.one_lt (hexp hp)
    have hodd : component n p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)
    have hmod := component_mod hn h3 hpm
    dsimp only [index]
    omega
  have hinj : Set.InjOn index (s : Set ℕ) := by
    intro p hp r hr he
    have hpr : component n p = component n r := by rw [← hindex hp, ← hindex hr, he]
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pow_inj'
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2) (hexp hp) (hexp hr) hpr).1
  have h := prod_le_bound (s.image index)
  rw [Finset.card_image_of_injOn hinj, Finset.prod_image hinj] at h
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) h
  intro p hp
  rw [hindex hp]

end OMA.FreiLowerBound

open OMA.FreiLowerBound OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H1_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have hd := two_dvd_of_isUnitaryPerfect hn
  have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd
  have heven : Even (n.factorization 2) := by
    rw [Nat.even_iff]
    by_contra he
    have h := three_dvd_two_pow_add_one (m := n.factorization 2) (by omega)
    have hs := successor_dvd hn hm
    change 1 + 2 ^ n.factorization 2 ∣ 2 * n at hs
    rw [add_comm] at hs
    have := h.trans hs
    omega
  refine ⟨heven, ?_, fun p hp _ => component_mod hn h3 hp⟩
  by_contra hsmall
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hc
  have hodd := (odd_product_bound hn h3).trans (bound_mono hc)
  have hfull := ratio_product hn
  rw [← Finset.mul_prod_erase _ _ hm] at hfull
  have htwo : 2 ≤ ratio (2 ^ n.factorization 2) * bound (n.factorization 2 + 1) := by
    rw [← hfull]
    exact mul_le_mul_of_nonneg_left hodd (zero_le_one.trans (one_le_ratio _))
  have he := Nat.even_iff.mp heven
  by_cases hlt : n.factorization 2 < 10
  · have hf : ratio (2 ^ n.factorization 2) ≤ ratio (2 ^ 2) :=
      ratio_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (not_le_of_gt small_bound) (htwo.trans (mul_le_mul hf (bound_mono (by omega))
      (bound_nonneg _) (zero_le_one.trans (one_le_ratio _))))
  · have hf : ratio (2 ^ n.factorization 2) ≤ ratio (2 ^ 10) :=
      ratio_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (not_le_of_gt large_bound) (htwo.trans (mul_le_mul hf (bound_mono (by omega))
      (bound_nonneg _) (zero_le_one.trans (one_le_ratio _))))

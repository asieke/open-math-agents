import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41

/-! A finite product bound for unitary perfect numbers coprime to three. -/

namespace FreiEstimate

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

def ratio (x : ℕ) : ℚ := (1 + (x : ℚ)) / x

lemma ratio_anti {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) : ratio v ≤ ratio u := by
  have hv : 0 < v := hu.trans_le huv
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hv) (by exact_mod_cast hu)]
  have h : (u : ℚ) ≤ v := by exact_mod_cast huv
  linarith

lemma ratio_nonneg (x : ℕ) : 0 ≤ ratio x := by
  unfold ratio
  positivity

-- For p not congruent to 1 modulo 3, the exponent must be at least two.
def weight (p : ℕ) : ℕ := if p % 3 = 1 then p else p ^ 2

def small : Finset ℕ :=
  (range 200).filter fun p => 3 < p ∧ p.Prime ∧ weight p < 200

-- Factor out ratio 200 for every odd prime. Only the small weights need a correction.
def correction (p : ℕ) : ℚ := ratio (weight p) / ratio 200

set_option maxRecDepth 8000 in
lemma correction_bound : (∏ p ∈ small, correction p) ≤ 38 / 25 := by
  decide +kernel

lemma odd_bound {S : Finset ℕ} {q : ℕ → ℕ}
    (hS : ∀ p ∈ S, 3 < p ∧ p.Prime ∧ weight p ≤ q p) :
    (∏ p ∈ S, ratio (q p)) ≤ ratio 200 ^ S.card * (38 / 25) := by
  have hbase : 0 < ratio 200 := by decide +kernel
  have hw (p : ℕ) (hp : 3 < p) : 0 < weight p := by
    unfold weight
    split <;> positivity
  have hc (p : ℕ) (hp : p ∈ small) : 1 ≤ correction p := by
    obtain ⟨_, hp3, _, hlt⟩ := mem_filter.mp hp
    exact (one_le_div hbase).mpr (ratio_anti (hw p hp3) hlt.le)
  calc
    _ ≤ ∏ p ∈ S, (ratio 200 * (if p ∈ small then correction p else 1)) := by
      apply prod_le_prod (fun p _ => ratio_nonneg _)
      intro p hp
      obtain ⟨hp3, hprime, hq⟩ := hS p hp
      by_cases hs : p ∈ small
      · rw [if_pos hs, correction, mul_comm (ratio 200), div_mul_cancel₀ _ hbase.ne']
        exact ratio_anti (hw p hp3) hq
      · rw [if_neg hs, mul_one]
        apply ratio_anti (by decide +kernel : 0 < 200)
        by_contra! hlt
        have hpw : p ≤ weight p := by
          unfold weight
          split
          · rfl
          · nlinarith
        exact hs (mem_filter.mpr ⟨mem_range.mpr (by omega), hp3, hprime, by omega⟩)
    _ = ratio 200 ^ S.card * ∏ p ∈ S ∩ small, correction p := by
      rw [prod_mul_distrib, prod_const, prod_ite_mem]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hbase.le _)
      refine le_trans (prod_le_prod_of_subset_of_one_le inter_subset_right ?_ ?_) correction_bound
      · intro p hp
        exact le_trans zero_le_one (hc p (mem_inter.mp hp).2)
      · intro p hp _
        exact hc p hp

lemma balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p)) = 2 := by
  have hs := prod_eq_two_mul hn
  have hq := prod_primeFactors_pow_self hn.2.ne'
  unfold ratio
  rw [prod_div_distrib, div_eq_iff]
  · push_cast
    have E : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
      exact_mod_cast hs
    have F : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast hq
    rw [E, F]
  · exact_mod_cast (show (∏ p ∈ n.primeFactors, p ^ n.factorization p) ≠ 0 by rw [hq]; exact hn.2.ne')

lemma residues {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have ht : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have := h.trans hs
    omega
  omega

lemma exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n := by
  let a := padicValNat 2 n
  have hf : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2
  have hres := residues hn h3 hmem
  rw [hf] at hres
  have he : Even a := by
    rw [Nat.even_iff]
    by_contra h
    have := three_dvd_two_pow_add_one (m := a) (by omega)
    omega
  refine ⟨he, ?_⟩
  change 50 ≤ a
  by_contra! hlt
  let S := n.primeFactors.erase 2
  have hcard : S.card ≤ a + 1 := by
    simpa only [S, filter_ne'] using card_odd_primeFactors_le hn
  have hodd := odd_bound (S := S) (q := fun p => p ^ n.factorization p) (by
    intro p hp
    have hm := mem_of_mem_erase hp
    have hp2 := ne_of_mem_erase hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hm)
    have he1 := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    refine ⟨by have := hprime.two_le; omega, hprime, ?_⟩
    unfold weight
    split_ifs with h
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ n.factorization p from he1))
    · apply Nat.pow_le_pow_right hprime.pos
      have hr := residues hn h3 hm
      by_contra! hlt'
      have heq : n.factorization p = 1 := by omega
      simp [heq, h] at hr)
  have hb := balance hn
  rw [← mul_prod_erase _ _ hmem, hf] at hb
  change ratio (2 ^ a) * (∏ p ∈ S, ratio (p ^ n.factorization p)) = 2 at hb
  have hc : 1 ≤ ratio 200 := by decide +kernel
  have bound (k b : ℕ) (hk : k ≤ a) (hb' : S.card ≤ b) :
      (2 : ℚ) ≤ ratio (2 ^ k) * (ratio 200 ^ b * (38 / 25)) := by
    rw [← hb]
    apply mul_le_mul (ratio_anti (by positivity) (Nat.pow_le_pow_right (by decide +kernel) hk))
      (hodd.trans ?_) (prod_nonneg fun p _ => ratio_nonneg _) (ratio_nonneg _)
    apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hb') (by norm_num)
  have hpar := Nat.even_iff.mp he
  by_cases ha : a ≤ 4
  · have := bound 2 5 (by omega) (by omega)
    exact (by decide +kernel : ¬ (2 : ℚ) ≤ ratio (2 ^ 2) * (ratio 200 ^ 5 * (38 / 25))) this
  · have := bound 6 49 (by omega) (by omega)
    exact (by decide +kernel : ¬ (2 : ℚ) ≤ ratio (2 ^ 6) * (ratio 200 ^ 49 * (38 / 25))) this

end FreiEstimate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  obtain ⟨he, hb⟩ := FreiEstimate.exponent_bound hn h3
  exact ⟨he, hb, fun _ hp _ => FreiEstimate.residues hn h3 hp⟩

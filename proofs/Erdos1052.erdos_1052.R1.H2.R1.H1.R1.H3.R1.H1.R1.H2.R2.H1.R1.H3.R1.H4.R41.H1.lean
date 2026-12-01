import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41

/-!
Each odd prime-power component is of the form `6 * i + 7`. Bounding its
abundance factor by the corresponding factor in the initial segment of
indices gives two finite product estimates, for exponents up to 8 and
for exponents from 10 through 48.
-/

namespace OMA.FreiBound

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_of_dvd_two_mul dvd_two_mul_of_src fact_pos fact2_eq pmod_two_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.SimpleSupport
  (ratio_product_explicit)

def ratio (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

def bound (k : ℕ) : ℚ := ∏ i ∈ Finset.range k, ratio (6 * i + 7)

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma ratio_anti {q r : ℕ} (hq : 0 < q) (hqr : q ≤ r) : ratio r ≤ ratio q := by
  unfold ratio
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast hq) (by exact_mod_cast hqr)) 1

lemma bound_mono : Monotone bound := by
  intro i j hij
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hij)
  · exact fun k _ => ratio_nonneg _
  · intro k _ _
    simp only [ratio, le_add_iff_nonneg_right]
    positivity

-- Adding the largest index costs at most the factor at the first unused position.
lemma prod_bound (s : Finset ℕ) : (∏ i ∈ s, ratio (6 * i + 7)) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert m s hm ih =>
    have hnot : m ∉ s := fun h => (hm m h).false
    have hsub : s ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hm i hi)
    have hcard : s.card ≤ m := by simpa using Finset.card_le_card hsub
    rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot, bound,
      Finset.prod_range_succ, mul_comm]
    exact mul_le_mul ih (ratio_anti (by omega) (by omega)) (ratio_nonneg _)
      (Finset.prod_nonneg fun _ _ => ratio_nonneg _)

lemma component_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h =>
    h3 (dvd_of_dvd_two_mul (by decide : Nat.Coprime 3 2) (dvd_two_mul_of_src hn hp h))
  omega

lemma odd_prod_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p)) ≤
      bound (padicValNat 2 n + 1) := by
  let s := n.primeFactors.erase 2
  let idx := fun p : ℕ => (p ^ n.factorization p - 7) / 6
  have hidx (p : ℕ) (hp : p ∈ s) : 6 * idx p + 7 = p ^ n.factorization p := by
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hpos := fact_pos hpn
    have hgt := Nat.one_lt_pow (by omega : n.factorization p ≠ 0) hprime.one_lt
    have hodd : Odd (p ^ n.factorization p) := (hprime.odd_of_ne_two hp2).pow
    have hmod := component_mod hn h3 hpn
    have htwo := Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 2 ∣ 6)
    have hthree := Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 3 ∣ 6)
    have hr := Nat.mod_lt (p ^ n.factorization p) (by decide : 0 < 6)
    obtain ⟨t, ht⟩ := hodd
    dsimp [idx]
    omega
  have hinj : Set.InjOn idx s := by
    intro p hp r hr he
    have heq := (hidx p hp).symm.trans ((congrArg (fun i => 6 * i + 7) he).trans (hidx r hr))
    have hpn := Finset.mem_of_mem_erase hp
    have hrn := Finset.mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hpn).pow_inj' (Nat.prime_of_mem_primeFactors hrn)
      (by have := fact_pos hpn; omega) (by have := fact_pos hrn; omega) heq).1
  calc
    (∏ p ∈ s, ratio (p ^ n.factorization p)) = ∏ i ∈ s.image idx, ratio (6 * i + 7) := by
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun p hp => congrArg ratio (hidx p hp).symm
    _ ≤ bound (s.image idx).card := prod_bound _
    _ ≤ bound (padicValNat 2 n + 1) := by
      apply bound_mono
      rw [Finset.card_image_of_injOn hinj]
      simpa only [s, Finset.filter_ne'] using card_odd_primeFactors_le hn

lemma small_bound : ratio (2 ^ 2) * bound 9 < 2 := by
  decide +kernel

lemma large_bound : ratio (2 ^ 10) * bound 49 < 2 := by
  decide +kernel

lemma exponent_bound {a : ℕ} (ha : 0 < a) (he : Even a) (hlt : a < 50) :
    ratio (2 ^ a) * bound (a + 1) < 2 := by
  obtain ⟨b, hb⟩ := he
  have hnonneg : 0 ≤ bound (a + 1) := Finset.prod_nonneg fun _ _ => ratio_nonneg _
  by_cases hsmall : a < 10
  · apply lt_of_le_of_lt _ small_bound
    exact mul_le_mul (ratio_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      (bound_mono (by omega)) hnonneg (ratio_nonneg _)
  · apply lt_of_le_of_lt _ large_bound
    exact mul_le_mul (ratio_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      (bound_mono (by omega)) hnonneg (ratio_nonneg _)

lemma result {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
  have hm : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hmod := component_mod hn h3 hm
  have he : Even (n.factorization 2) := by
    rw [Nat.even_iff]
    by_contra h
    have ht := pmod_two_odd (q := 2) (by decide) (show n.factorization 2 % 2 = 1 by omega)
    omega
  rw [fact2_eq n] at he
  refine ⟨he, ?_, fun p hp _ => component_mod hn h3 hp⟩
  by_contra hlt
  have hpos := fact_pos hm
  rw [fact2_eq] at hpos
  have hlt' := exponent_bound hpos he (by omega)
  have hprod : (∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p)) = 2 := by
    simpa only [ratio, Nat.cast_pow] using ratio_product_explicit hn
  rw [← Finset.mul_prod_erase _ _ hm, fact2_eq] at hprod
  have hle := mul_le_mul_of_nonneg_left (odd_prod_bound hn h3) (ratio_nonneg (2 ^ padicValNat 2 n))
  linarith

end OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H1 := by
  intro n hn h3
  exact OMA.FreiBound.result hn h3

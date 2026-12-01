import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41

/-! Bounds on the exponent of two in a unitary perfect number prime to three. -/

namespace OMA.FreiExponent

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- The contribution of an exact prime power to the ratio of the unitary divisor sum to n. -/
def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  have : 0 ≤ 1 / (q : ℚ) := by positivity
  linarith

lemma ratio_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x :=
  add_le_add le_rfl (one_div_le_one_div_of_le (by exact_mod_cast hx : (0 : ℚ) < x)
    (by exact_mod_cast hxy : (x : ℚ) ≤ y))

/-- An upper bound obtained by placing the remaining powers six units apart. -/
def spacedProduct : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * spacedProduct k (b + 6)

lemma one_le_spacedProduct (k b : ℕ) : 1 ≤ spacedProduct k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_ratio b) (ih (b + 6))

lemma prod_le_spacedProduct (k b : ℕ) (S : Finset ℕ) (hc : S.card ≤ k) (hb : 0 < b)
    (hs : ∀ q ∈ S, b ≤ q ∧ q % 6 = 1) : ∏ q ∈ S, ratio q ≤ spacedProduct k b := by
  induction k generalizing b S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this, spacedProduct]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using one_le_spacedProduct (k + 1) b
    let x := S.min' hne
    have hx : x ∈ S := min'_mem S hne
    have hxprop := hs x hx
    have hc' := card_erase_add_one hx
    have hr := ih (b + 6) (S.erase x) (by omega) (by omega) (by
      intro y hy
      have hyprop := hs y (mem_of_mem_erase hy)
      have hle : x ≤ y := min'_le S y (mem_of_mem_erase hy)
      have hne' := ne_of_mem_erase hy
      exact ⟨by omega, hyprop.2⟩)
    rw [← mul_prod_erase S ratio hx, spacedProduct]
    exact mul_le_mul (ratio_antitone hb hxprop.1) hr
      (prod_nonneg fun q _ => le_trans zero_le_one (one_le_ratio q))
      (le_trans zero_le_one (one_le_ratio b))

lemma small_exponents :
    ∀ i : Fin 24, ratio (2 ^ (2 * (i.val + 1))) *
      spacedProduct (2 * (i.val + 1) + 1) 7 < 2 := by
  decide +kernel

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hpow : p ^ n.factorization p ∣ n := by
    have hd := dvd_prod_of_mem (fun r => r ^ n.factorization r) hp
    rwa [prod_primeFactors_pow_self hn.2.ne'] at hd
  have h0 : ¬3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans hpow)
  have h2 : ¬3 ∣ 1 + p ^ n.factorization p := fun hd =>
    h3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hp hd))
  omega

lemma prod_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  let q (p : ℕ) := p ^ n.factorization p
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have htop : ∏ p ∈ n.primeFactors, (1 + (q p : ℚ)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hbot : ∏ p ∈ n.primeFactors, (q p : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have heq (p : ℕ) (hp : p ∈ n.primeFactors) : ratio (q p) = (1 + (q p : ℚ)) / q p := by
    have hq : q p ≠ 0 := pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hq' : (q p : ℚ) ≠ 0 := by exact_mod_cast hq
    unfold ratio
    field_simp
    ring
  rw [prod_congr rfl heq, prod_div_distrib, htop, hbot]
  field_simp

lemma odd_prod_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤
      spacedProduct (padicValNat 2 n + 1) 7 := by
  let P := n.primeFactors.erase 2
  let q (p : ℕ) := p ^ n.factorization p
  have hcard := card_primeFactors_le hn
  have herase := card_erase_add_one h2
  have hc : (P.image q).card ≤ padicValNat 2 n + 1 :=
    (card_image_le).trans (by dsimp [P]; omega)
  have hinj : Set.InjOn q (P : Set ℕ) := by
    intro p hp r hr heq
    have hp' := mem_of_mem_erase hp
    have hr' := mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj'
      (Nat.prime_of_mem_primeFactors hr') (Nat.ne_of_gt (fact_pos hp'))
      (Nat.ne_of_gt (fact_pos hr')) heq).1
  change ∏ p ∈ P, ratio (q p) ≤ _
  rw [← prod_image hinj]
  apply prod_le_spacedProduct _ _ _ hc (by decide)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  have hpf := mem_of_mem_erase hp
  have hprime := Nat.prime_of_mem_primeFactors hpf
  have hodd : Odd (q p) := (hprime.odd_of_ne_two (ne_of_mem_erase hp)).pow
  have hmod2 := Nat.odd_iff.mp hodd
  have hmod3 : q p % 3 = 1 := power_mod_three hn h3 hpf
  have hgt : 1 < q p := Nat.one_lt_pow (Nat.ne_of_gt (fact_pos hpf)) hprime.one_lt
  omega

end OMA.FreiExponent

open OMA.FreiExponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos pmod_two_odd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41.H1 := by
  intro n hn h3
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hmod := power_mod_three hn h3 h2
  have he : n.factorization 2 % 2 = 0 := by
    by_contra h
    have := pmod_two_odd (q := 2) (e := n.factorization 2) (by decide) (by omega)
    omega
  have ha := fact_pos h2
  rw [fact2_eq] at ha he
  refine ⟨Nat.even_iff.mpr he, ?_, fun p hp _ => power_mod_three hn h3 hp⟩
  by_contra hlt
  let i : Fin 24 := ⟨padicValNat 2 n / 2 - 1, by omega⟩
  have hi : 2 * (i.val + 1) = padicValNat 2 n := by dsimp [i]; omega
  have hsmall := small_exponents i
  rw [hi] at hsmall
  have hbalance := prod_ratio hn
  rw [← Finset.mul_prod_erase _ _ h2, fact2_eq] at hbalance
  have hub := mul_le_mul_of_nonneg_left (odd_prod_bound hn h3 h2)
    (le_trans zero_le_one (one_le_ratio (2 ^ padicValNat 2 n)))
  linarith

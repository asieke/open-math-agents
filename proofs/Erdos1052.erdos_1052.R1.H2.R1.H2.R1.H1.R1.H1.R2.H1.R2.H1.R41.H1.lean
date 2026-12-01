import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41

/-! Bounds for the product over exact prime powers of a unitary perfect number. -/

namespace FreiBound

def ratio (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

/-- Product of the ratios for the first k terms of the progression b, b + 6, ... . -/
def envelope : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * envelope k (b + 6)

lemma ratio_one_le (q : ℕ) : 1 ≤ ratio q := by
  exact le_add_of_nonneg_right (by positivity : 0 ≤ (q : ℚ)⁻¹)

lemma ratio_decreasing {q r : ℕ} (hq : 0 < q) (hle : q ≤ r) : ratio r ≤ ratio q := by
  unfold ratio
  exact add_le_add le_rfl (inv_anti₀ (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hle))

lemma envelope_one_le (k b : ℕ) : 1 ≤ envelope k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (ratio_one_le _) (ih _)

lemma product_bound (k b : ℕ) (S : Finset ℕ) (hc : S.card ≤ k)
    (hb : 0 < b) (hS : ∀ x ∈ S, b ≤ x ∧ x % 6 = 1) :
    ∏ x ∈ S, ratio x ≤ envelope k b := by
  induction k generalizing b S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this, envelope]
  | succ k ih =>
    by_cases hn : S.Nonempty
    · let m := S.min' hn
      have hm : m ∈ S := S.min'_mem hn
      obtain ⟨hbm, hmod⟩ := hS m hm
      -- Every remaining element exceeds the minimum by at least six.
      have hrest := ih (b + 6) (S.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)
        (by omega) (by
          intro x hx
          obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
          have hmx : m ≤ x := S.min'_le _ hxS
          obtain ⟨_, hxm⟩ := hS x hxS
          exact ⟨by omega, hxm⟩)
      rw [← Finset.mul_prod_erase S ratio hm, envelope]
      exact mul_le_mul (ratio_decreasing hb hbm) hrest
        (Finset.prod_nonneg fun i _ => (ratio_one_le i).trans' zero_le_one)
        ((ratio_one_le _).trans' zero_le_one)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty]
      exact envelope_one_le _ _

lemma single_bound : envelope 1 7 < 2 := by decide +kernel

lemma small_bound : ratio 4 * envelope 9 7 < 2 := by decide +kernel

lemma large_bound : ratio 512 * envelope 49 7 < 2 := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)

lemma full_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hd : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hs : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hdiv (p : ℕ) (hp : p ∈ n.primeFactors) :
      ratio (p ^ n.factorization p) =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hpos := (Nat.prime_of_mem_primeFactors hp).pos
    have hq : (p : ℚ) ^ n.factorization p ≠ 0 := by positivity
    simp only [ratio, Nat.cast_pow]
    field_simp
    ring
  rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib, hd, hs]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  rw [prod_eq_two_mul hn] at hs
  have hns : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have := h.trans hs
    omega
  omega

lemma odd_product_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (k : ℕ) (hk : padicValNat 2 n + 1 ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤ envelope k 7 := by
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hc := card_odd_primeFactors_le hn
  rw [Finset.filter_ne'] at hc
  have he {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn f S := by
    intro p hp r hr hpr
    have hp' := Finset.mem_of_mem_erase (show p ∈ n.primeFactors.erase 2 from hp)
    have hr' := Finset.mem_of_mem_erase (show r ∈ n.primeFactors.erase 2 from hr)
    apply Nat.prime_eq_prime_of_dvd_pow (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hr') (m := n.factorization r)
    change p ∣ f r
    rw [← hpr]
    exact dvd_pow_self _ (he hp').ne'
  have hb := product_bound k 7 (S.image f) ((Finset.card_image_le.trans hc).trans hk)
    (by decide) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp (show p ∈ n.primeFactors.erase 2 from hp)
      have hprime := Nat.prime_of_mem_primeFactors hp'
      have hodd : f p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)
      have hmod : f p % 3 = 1 := power_mod_three hn h3 p hp'
      have hgt : 1 < f p := Nat.one_lt_pow (he hp').ne' hprime.one_lt
      exact ⟨by omega, by omega⟩)
  rw [Finset.prod_image hinj] at hb
  exact hb

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hprod := full_product hn
  have htwo : 2 ∈ n.primeFactors := by
    by_contra hnot
    have hnd : ¬ 2 ∣ n := fun h => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.2.ne'⟩)
    have hz : a = 0 := hfac.symm.trans (Nat.factorization_eq_zero_of_not_dvd hnd)
    have hle := odd_product_bound hn h3 1 (by change a + 1 ≤ 1; omega)
    rw [Finset.erase_eq_of_notMem hnot, hprod] at hle
    exact (not_lt_of_ge hle) single_bound
  have hm := power_mod_three hn h3 2 htwo
  rw [hfac] at hm
  have hev : Even a := by
    by_contra h
    obtain ⟨d, hd⟩ := Nat.not_even_iff_odd.mp h
    rw [hd, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hm
    norm_num at hm
  refine ⟨hev, ?_, fun p hp _ => power_mod_three hn h3 p hp⟩
  change 50 ≤ a
  by_contra hlow
  have ha : 0 < a := hfac ▸ Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors htwo)
  obtain ⟨d, hd⟩ := hev
  rw [← Finset.mul_prod_erase _ _ htwo, hfac] at hprod
  have hbound (L K : ℕ) (hL : 0 < L) (hl : L ≤ 2 ^ a) (hk : a + 1 ≤ K) :
      (2 : ℚ) ≤ ratio L * envelope K 7 := by
    rw [← hprod]
    exact mul_le_mul (ratio_decreasing hL hl) (odd_product_bound hn h3 K hk)
      (Finset.prod_nonneg fun _ _ => (ratio_one_le _).trans' zero_le_one)
      ((ratio_one_le _).trans' zero_le_one)
  -- In each range, use the smallest possible power of two and the largest possible count.
  by_cases hs : a ≤ 8
  · have hp : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hbound 4 9 (by decide) hp (by omega))) small_bound
  · have hp : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hbound 512 49 (by decide) hp (by omega))) large_bound

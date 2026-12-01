import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41

/-! Bounds on the unitary divisor sum when the number is prime to three. -/

namespace FreiBound

open OMA.R_Erdos1052_erdos_1052_R1

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

def progressionProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, s => s * progressionProd k (s + 6)

lemma progression_pos (k s : ℕ) (hs : 0 < s) : 0 < progressionProd k s := by
  induction k generalizing s with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos hs (ih _ (by omega))

def bound (k s : ℕ) : ℚ :=
  (progressionProd k (s + 1) : ℚ) / progressionProd k s

lemma bound_step (k s : ℕ) :
    bound (k + 1) s = ratio s * bound k (s + 6) := by
  simp only [bound, progressionProd, ratio, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_div_mul_comm]
  rw [show s + 1 + 6 = s + 6 + 1 by omega, add_comm (s : ℚ) 1]

lemma ratio_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  have hpos : 0 < (q : ℚ) := by exact_mod_cast hq
  rw [ratio, le_div_iff₀ hpos]
  linarith

lemma ratio_antitone {q s : ℕ} (hs : 0 < s) (hsq : s ≤ q) : ratio q ≤ ratio s := by
  have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
  have hq' : 0 < (q : ℚ) := by exact_mod_cast hs.trans_le hsq
  have hle : (s : ℚ) ≤ q := by exact_mod_cast hsq
  rw [ratio, ratio, div_le_div_iff₀ hq' hs']
  linarith

lemma bound_ge_one (k s : ℕ) (hs : 0 < s) : 1 ≤ bound k s := by
  induction k generalizing s with
  | zero => simp [bound, progressionProd]
  | succ k ih =>
    rw [bound_step]
    exact one_le_mul_of_one_le_of_one_le (ratio_ge_one hs) (ih _ (by omega))

-- Removing the minimum advances the lower bound for the next term by six.
lemma odd_product_bound (k : ℕ) (S : Finset ℕ) (s : ℕ) (hs : s % 6 = 1)
    (hc : S.card ≤ k) (hS : ∀ x ∈ S, s ≤ x ∧ x % 6 = 1) :
    ∏ x ∈ S, ratio x ≤ bound k s := by
  induction k generalizing s S with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, bound, progressionProd]
  | succ k ih =>
    by_cases h : S.Nonempty
    · let m := S.min' h
      have hm : m ∈ S := S.min'_mem h
      obtain ⟨hsm, hm6⟩ := hS m hm
      have htail := ih (S.erase m) (s + 6) (by omega)
        (by rw [Finset.card_erase_of_mem hm]; omega) (by
          intro x hx
          obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
          have hmx : m ≤ x := S.min'_le x hxS
          have hx6 := (hS x hxS).2
          exact ⟨by omega, hx6⟩)
      rw [← Finset.mul_prod_erase S ratio hm, bound_step]
      exact mul_le_mul (ratio_antitone (by omega) hsm) htail
        (Finset.prod_nonneg fun x _ => by unfold ratio; positivity)
        (by unfold ratio; positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty]
      exact bound_ge_one _ _ (by omega)

-- When the exponent is zero, the factor for the prime two is absent from the product.
def twoNumer (a : ℕ) : ℕ := if a = 0 then 1 else 2 ^ a + 1

def twoRatio (a : ℕ) : ℚ := (twoNumer a : ℚ) / (2 : ℚ) ^ a

-- Cross-multiplication leaves an inequality between two products of natural numbers.
lemma finite_check : ∀ i : Fin 50,
    twoNumer i.val * progressionProd (i.val + 1) 8 <
      2 * 2 ^ i.val * progressionProd (i.val + 1) 7 := by
  decide +kernel

lemma small_exponent {a : ℕ} (ha : a < 50) :
    twoRatio a * bound (a + 1) 7 < 2 := by
  have h := finite_check ⟨a, ha⟩
  have hq : (twoNumer a : ℚ) * (progressionProd (a + 1) 8 : ℚ) <
      2 * (2 : ℚ) ^ a * (progressionProd (a + 1) 7 : ℚ) := by exact_mod_cast h
  have hpos : 0 < (progressionProd (a + 1) 7 : ℚ) := by
    exact_mod_cast progression_pos (a + 1) 7 (by decide)
  rw [twoRatio, bound, ← mul_div_mul_comm, div_lt_iff₀ (by positivity)]
  linarith

lemma residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have h2n : ¬ 3 ∣ 2 * n := by omega
  have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h => h2n (h.trans hd)
  omega

lemma exponent_even {a : ℕ} (h : 2 ^ a % 3 = 1) : Even a := by
  by_contra he
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
  have hf : (2 ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [hk, pow_succ, pow_mul, Nat.mul_mod, hf] at h
  norm_num at h

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hnum : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (n : ℚ) := by exact_mod_cast prod_eq_two_mul hn
  have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  simp only [ratio, Finset.prod_div_distrib, hnum, hden, mul_div_cancel_right₀ _ hn']

lemma exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

lemma exponent_zero {n : ℕ} (hn : n ≠ 0) (hp : 2 ∉ n.primeFactors) :
    n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hp (Nat.prime_two.mem_primeFactors h hn)

lemma split_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    twoRatio (n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) = 2 := by
  have hall := ratio_product hn
  by_cases hp : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ hp] at hall
    simpa [twoRatio, twoNumer, (exponent_pos hp).ne', ratio, add_comm] using hall
  · simpa [exponent_zero hn.2.ne' hp, twoRatio, twoNumer, Finset.erase_eq_of_notMem hp] using hall

lemma odd_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤
      bound (n.factorization 2 + 1) 7 := by
  let P := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hc := card_odd_primeFactors_le hn
  rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hc
  have hinj : Set.InjOn f P := by
    intro p hp q hq h
    have hp' := Finset.mem_of_mem_erase hp
    have hq' := Finset.mem_of_mem_erase hq
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hq')
      (exponent_pos hp').ne' (exponent_pos hq').ne' h).1
  have hb := odd_product_bound (n.factorization 2 + 1) (P.image f) 7 (by decide)
    ((Finset.card_image_le).trans hc) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hp'
      have hodd : Odd (f p) := (hprime.odd_of_ne_two hp2).pow
      have hmod := residue hn h3 hp'
      have hgt : 1 < f p := one_lt_pow₀ hprime.one_lt (exponent_pos hp').ne'
      change f p % 3 = 1 at hmod
      rw [Nat.odd_iff] at hodd
      constructor <;> omega)
  rwa [Finset.prod_image hinj] at hb

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  refine ⟨?_, ?_, fun p hp _ => residue hn h3 hp⟩
  · by_cases hp : 2 ∈ n.primeFactors
    · exact exponent_even (residue hn h3 hp)
    · simp [exponent_zero hn.2.ne' hp]
  · by_contra! ha
    have hle := mul_le_mul_of_nonneg_left (odd_bound hn h3)
      (show 0 ≤ twoRatio (n.factorization 2) by unfold twoRatio; positivity)
    rw [split_product hn] at hle
    exact (small_exponent ha).not_ge hle

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41

/-! Bounds for the product over the exact prime powers of a unitary perfect number. -/

namespace Frei1052

open OMA.R_Erdos1052_erdos_1052_R1

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, t => ratio t * bound k (t + 6)

lemma small_bound : ratio 4 * bound 9 7 < 2 := by decide +kernel

set_option maxRecDepth 8000 in
lemma large_bound : ratio 1024 * bound 49 7 < 2 := by decide +kernel

lemma single_bound : bound 1 7 < 2 := by decide +kernel

lemma ratio_one_le (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  have : 0 ≤ 1 / (q : ℚ) := by positivity
  linarith

lemma ratio_anti {t q : ℕ} (ht : 0 < t) (h : t ≤ q) : ratio q ≤ ratio t := by
  unfold ratio
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have h' : (t : ℚ) ≤ q := by exact_mod_cast h
  exact add_le_add (le_refl 1) (one_div_le_one_div_of_le ht' h')

lemma bound_one_le (k t : ℕ) : 1 ≤ bound k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (ratio_one_le t) (ih _)

lemma bound_prod (k : ℕ) (T : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (hcard : T.card ≤ k) (hmin : ∀ q ∈ T, t ≤ q) (hmod : ∀ q ∈ T, q % 6 = 1) :
    ∏ q ∈ T, ratio q ≤ bound k t := by
  classical
  induction k generalizing T t with
  | zero =>
    have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, bound]
  | succ k ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using bound_one_le (k + 1) t
    let m := T.min' hne
    have hm : m ∈ T := Finset.min'_mem T hne
    have hm' := hmin m hm
    have hrest : ∀ q ∈ T.erase m, t + 6 ≤ q := by
      intro q hq
      obtain ⟨hne', hq'⟩ := Finset.mem_erase.mp hq
      have hl : m ≤ q := Finset.min'_le T q hq'
      have hqm := hmod q hq'
      have hmm := hmod m hm
      omega
    have hb := ih (T.erase m) (t + 6) (by omega)
      (by rw [Finset.card_erase_of_mem hm]; omega) hrest
      (fun q hq => hmod q (Finset.mem_of_mem_erase hq))
    rw [← Finset.mul_prod_erase T ratio hm]
    exact mul_le_mul (ratio_anti ht hm') hb
      (Finset.prod_nonneg fun q _ => (zero_le_one.trans (ratio_one_le q)))
      (zero_le_one.trans (ratio_one_le t))

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : p ^ n.factorization p ∣ n := by
    conv_rhs => rw [← prod_primeFactors_pow_self hn.2.ne']
    exact Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hp
  have hs : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans hd)
  have h2n : ¬ 3 ∣ 2 * n := by omega
  have hqs : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h => h2n (h.trans hs)
  omega

lemma full_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hterm : ∀ p ∈ n.primeFactors, ratio (p ^ n.factorization p) =
      ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpos : 0 < p ^ n.factorization p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hpos' : (0 : ℚ) < (p ^ n.factorization p : ℕ) := by exact_mod_cast hpos
    rw [ratio, Nat.cast_add, Nat.cast_one, add_div, div_self hpos'.ne', add_comm]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne', Nat.cast_mul, mul_div_cancel_right₀ _ hn']
  norm_num

lemma odd_prod_bound {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hc : (n.primeFactors.erase 2).card ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤ bound k 7 := by
  classical
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  let T := S.image f
  have hexp {p : ℕ} (hp : p ∈ S) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).ne'
  have hinj : Set.InjOn f S := by
    intro p hp q hq heq
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pow_inj'
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)) (hexp hp) (hexp hq) heq).1
  have hT : ∀ q ∈ T, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpn
    have hgt : 1 < f p := one_lt_pow₀ hp'.one_lt (hexp hp)
    have ho : f p % 2 = 1 := Nat.odd_iff.mp ((hp'.odd_of_ne_two hp2).pow)
    have hm : f p % 3 = 1 := power_mod_three hn h3 hpn
    omega
  have hprod := bound_prod k T 7 (by decide) (Finset.card_image_le.trans hc)
    (fun q hq => (hT q hq).1) (fun q hq => (hT q hq).2)
  change ∏ q ∈ S.image f, ratio q ≤ _ at hprod
  rw [Finset.prod_image hinj] at hprod
  exact hprod

lemma even_exp {a : ℕ} (h : 2 ^ a % 3 = 1) : Even a := by
  by_contra hne
  obtain ⟨b, rfl⟩ := (Nat.not_even_iff_odd.mp hne).exists_bit1
  have hh : 2 ^ (2 * b) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [pow_succ, Nat.mul_mod, hh] at h
  norm_num at h

end Frei1052

open Frei1052 OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41.H1 := by
  classical
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have hcard : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    have h := card_odd_primeFactors_le hn
    have heq : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors.erase 2 := by
      ext p
      simp [and_comm]
    rwa [heq, ← Nat.factorization_def n Nat.prime_two] at h
  have htwo : 2 ∈ n.primeFactors := by
    by_contra hn2
    have hd : ¬ 2 ∣ n := fun hd => hn2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hcard
    have hb := odd_prod_bound hn h3 hcard
    rw [Finset.erase_eq_of_notMem hn2, full_ratio hn] at hb
    exact (not_lt_of_ge hb) single_bound
  have he := even_exp (power_mod_three hn h3 htwo)
  refine ⟨he, ?_, fun _ hp _ => power_mod_three hn h3 hp⟩
  by_contra hlow
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htwo)
  obtain ⟨b, hb⟩ := he
  have hbound (lo k : ℕ) (hlo : lo ≤ n.factorization 2) (hk : (n.primeFactors.erase 2).card ≤ k) :
      2 ≤ ratio (2 ^ lo) * bound k 7 := by
    have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => ratio (p ^ n.factorization p)) htwo
    rw [full_ratio hn] at hsplit
    rw [← hsplit]
    apply mul_le_mul (ratio_anti (by positivity) (Nat.pow_le_pow_right (by decide) hlo))
      (odd_prod_bound hn h3 hk)
    · exact Finset.prod_nonneg fun p _ => zero_le_one.trans (ratio_one_le _)
    · exact zero_le_one.trans (ratio_one_le _)
  by_cases ha : n.factorization 2 < 10
  · exact (not_lt_of_ge (hbound 2 9 (by omega) (by omega))) small_bound
  · exact (not_lt_of_ge (hbound 10 49 (by omega) (by omega))) large_bound

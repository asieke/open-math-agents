import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41

/-! Bounds for the product over exact prime powers of a unitary perfect number. -/

namespace FreiBound41

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

def bound (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio (6 * i + 1) * bound (i + 1) k

lemma small_bound : ratio 4 * bound 1 9 < 2 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma large_bound : ratio 512 * bound 1 49 < 2 := by decide +kernel

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma ratio_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  rw [ratio, le_div_iff₀ hq']
  linarith

lemma ratio_antitone {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : ratio q ≤ ratio p := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ratio, ratio, div_le_div_iff₀ (by linarith) hp']
  nlinarith

lemma bound_ge_one (i k : ℕ) : 1 ≤ bound i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (ratio_ge_one (by omega)) (ih (i + 1))

lemma product_bound (k i : ℕ) (S : Finset ℕ) (hcard : S.card ≤ k)
    (hS : ∀ q ∈ S, 6 * i + 1 ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ S, ratio q ≤ bound i k := by
  induction k generalizing i S with
  | zero =>
    have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hempty, bound]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using bound_ge_one i (k + 1)
    let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    obtain ⟨hmge, hmod⟩ := hS m hm
    have htail := ih (i + 1) (S.erase m) (by rw [Finset.card_erase_of_mem hm]; omega) (by
      intro q hq
      obtain ⟨hqm, hqS⟩ := Finset.mem_erase.mp hq
      have hmq : m ≤ q := Finset.min'_le S q hqS
      have hr := (hS q hqS).2
      exact ⟨by omega, hr⟩)
    rw [← Finset.mul_prod_erase S ratio hm, bound]
    exact mul_le_mul (ratio_antitone (by omega) hmge) htail
      (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg _)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hnum : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  simp only [ratio, Finset.prod_div_distrib, hnum, hden]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.2.ne')

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ 1 + p ^ n.factorization p :=
    fun h => h3 (dvd_of_dvd_two_mul (by decide : Nat.Coprime 3 2) (dvd_two_mul_of_src hn hp h))
  omega

lemma power_mod_six {q : ℕ} (hodd : Odd q) (hmod : q % 3 = 1) : q % 6 = 1 := by
  have h₂ : q % 6 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    exact Nat.odd_iff.mp hodd
  have h₃ : q % 6 % 3 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
  have hlt := Nat.mod_lt q (by decide : 0 < 6)
  interval_cases q % 6 <;> omega

end FreiBound41

open FreiBound41
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,
      hn.2.ne'⟩
  have ha : n.factorization 2 = a := fact2_eq n
  have ha₁ : 1 ≤ a := ha ▸ fact_pos h2
  have heven : Even a := by
    apply Nat.even_iff.mpr
    by_contra h
    have hr := power_mod_three hn h3 h2
    rw [ha] at hr
    have := pmod_two_odd (by decide : 2 % 3 = 2) (by omega : a % 2 = 1)
    omega
  refine ⟨heven, ?_, fun p hp _ => power_mod_three hn h3 hp⟩
  change 50 ≤ a
  by_contra hsmall
  let P := n.primeFactors.erase 2
  let Q := P.image fun p => p ^ n.factorization p
  have hcard : Q.card ≤ a + 1 := by
    apply le_trans Finset.card_image_le
    simpa only [P, ← Finset.filter_ne'] using OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hQ : ∀ q ∈ Q, 6 * 1 + 1 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hr := power_mod_six ((hprime.odd_of_ne_two hp2).pow) (power_mod_three hn h3 hpn)
    have hgt := Nat.one_lt_pow (by have := fact_pos hpn; omega : n.factorization p ≠ 0) hprime.one_lt
    exact ⟨by omega, hr⟩
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) P := by
    intro p hp q hq h
    have hp' := Finset.mem_of_mem_erase (show p ∈ n.primeFactors.erase 2 from hp)
    have hq' := Finset.mem_of_mem_erase (show q ∈ n.primeFactors.erase 2 from hq)
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hq')
      (by have := fact_pos hp'; omega) (by have := fact_pos hq'; omega) h).1
  have hprod : ratio (2 ^ a) * ∏ q ∈ Q, ratio q = 2 := by
    dsimp only [Q, P]
    rw [Finset.prod_image hinj, ← ha,
      Finset.mul_prod_erase n.primeFactors (fun p => ratio (p ^ n.factorization p)) h2]
    exact ratio_product hn
  have impossible (m k : ℕ) (hm : m ≤ a) (hk : Q.card ≤ k)
      (hb : ratio (2 ^ m) * bound 1 k < 2) : False := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hle := mul_le_mul (ratio_antitone (pow_pos (by decide : 0 < 2) m) hpow)
      (product_bound k 1 Q hk hQ) (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg _)
    rw [hprod] at hle
    exact (not_lt_of_ge hle) hb
  obtain ⟨t, ht⟩ := heven
  by_cases h : a < 9
  · exact impossible 2 9 (by omega) (by omega) small_bound
  · exact impossible 9 49 (by omega) (by omega) large_bound

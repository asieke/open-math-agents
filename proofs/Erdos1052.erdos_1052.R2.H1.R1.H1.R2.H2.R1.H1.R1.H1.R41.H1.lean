import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41

/-! A bound on the product of abundancy factors at distinct odd prime powers congruent to one modulo three. -/

namespace OMA.FreiBound

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma ratio_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast hq : (0 : ℚ) < q)]
  linarith

lemma ratio_antitone {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) : ratio v ≤ ratio u := by
  have hv := hu.trans_le huv
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hv : (0 : ℚ) < v) (by exact_mod_cast hu : (0 : ℚ) < u)]
  have h : (u : ℚ) ≤ v := by exact_mod_cast huv
  linarith only [h]

def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, j => ratio (6 * j + 1) * bound k (j + 1)

lemma bound_ge_one (k j : ℕ) : 1 ≤ bound k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (ratio_ge_one (by omega)) (ih (j + 1))

lemma prod_ratio_le (Q : Finset ℕ) (k j : ℕ) (hc : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, 6 * j + 1 ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, ratio q) ≤ bound k j := by
  induction Q using Finset.induction_on_min generalizing k j with
  | empty => simpa using bound_ge_one k j
  | insert m Q hmin ih =>
    have hm : m ∉ Q := fun h => (lt_irrefl m) (hmin m h)
    rw [Finset.card_insert_of_notMem hm] at hc
    cases k with
    | zero => omega
    | succ k =>
      have hlow := (hQ m (Finset.mem_insert_self ..)).1
      have htail : ∀ q ∈ Q, 6 * (j + 1) + 1 ≤ q ∧ q % 6 = 1 := by
        intro q hq
        have hres := (hQ q (Finset.mem_insert_of_mem hq)).2
        have hlt := hmin q hq
        exact ⟨by omega, hres⟩
      rw [Finset.prod_insert hm]
      exact mul_le_mul (ratio_antitone (by omega) hlow)
        (ih k (j + 1) (by omega) htail)
        (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg _)

set_option maxRecDepth 4096 in
lemma small_bound : ratio (2 ^ 5) * bound 9 1 < 2 := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma large_bound : ratio (2 ^ 9) * bound 49 1 < 2 := by
  decide +kernel

lemma residue {n q : ℕ} (hn : ¬ 3 ∣ n) (ht : ¬ 3 ∣ 2 * n)
    (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) : q % 3 = 1 := by
  have hq : ¬ 3 ∣ q := fun h => hn (h.trans hd)
  have hs' : ¬ 3 ∣ 1 + q := fun h => ht (h.trans hs)
  omega

lemma ratio_balance {n a : ℕ} {Q : Finset ℕ} (hn : 0 < n)
    (hself : n = 2 ^ a * ∏ q ∈ Q, q)
    (hsum : (1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n) :
    ratio (2 ^ a) * (∏ q ∈ Q, ratio q) = 2 := by
  have hnum : (1 + ((2 ^ a : ℕ) : ℚ)) * (∏ q ∈ Q, (1 + (q : ℚ))) = 2 * (n : ℚ) := by
    exact_mod_cast hsum
  have hden : ((2 ^ a : ℕ) : ℚ) * (∏ q ∈ Q, (q : ℚ)) = n := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hself.symm
  simp only [ratio, Finset.prod_div_distrib, div_mul_div_comm, hnum, hden]
  exact (div_eq_iff (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)).mpr rfl

end OMA.FreiBound

open OMA.FreiBound
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have h5 : 5 ≤ a := by
    by_contra! h
    rcases small_two_exponent hn h with e | e | e <;> subst n <;> exact h3 (by decide)
  have ha : a ≠ 0 := by omega
  have h3t : ¬ 3 ∣ 2 * n := fun h =>
    h3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * ∏ q ∈ Q, q at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg ha] at hsum
  have he : Even a := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hd : 3 ∣ 1 + 2 ^ a := by
      simpa [Nat.add_comm] using ho.nat_add_dvd_pow_add_pow 2 1
    exact h3t (hsum ▸ dvd_mul_of_dvd_left hd _)
  refine ⟨he, ?_, ?_⟩
  · change 50 ≤ a
    by_contra! hsmall
    have hQ : ∀ q ∈ Q, 6 * 1 + 1 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hd : q ∣ n := by
        rw [hself]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq) _
      have hs : 1 + q ∣ 2 * n := by
        rw [← hsum]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x) hq) _
      have hr := residue h3 h3t hd hs
      obtain ⟨⟨i, hi⟩, hge⟩ := hodd q hq
      have hrem : q % 6 = 1 := by omega
      exact ⟨by omega, hrem⟩
    have hpow : 2 ^ Q.card ∣ 2 * n := by
      rw [← hsum]
      apply dvd_mul_of_dvd_right
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => (odd_one.add_odd (hodd q hq).1).two_dvd)
    have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hpow
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hc
    change Q.card ≤ 1 + a at hc
    have hbal := ratio_balance hn.2 hself hsum
    have hcomp (l k : ℕ) (hl : l ≤ a) (hk : Q.card ≤ k) :
        (2 : ℚ) ≤ ratio (2 ^ l) * bound k 1 := by
      rw [← hbal]
      exact mul_le_mul (ratio_antitone (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hl))
        (prod_ratio_le Q k 1 hk hQ) (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg _)
    by_cases h9 : 9 ≤ a
    · obtain ⟨b, hb⟩ := he
      exact (not_lt_of_ge (hcomp 9 49 h9 (by omega))) large_bound
    · exact (not_lt_of_ge (hcomp 5 9 h5 (by omega))) small_bound
  · intro p hp _
    apply residue h3 h3t (Nat.ordProj_dvd n p)
    have hbal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp

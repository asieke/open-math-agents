import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41

/-! Exact bounds for the product of the contributions from the odd prime powers. -/

namespace FreiBound

def ratio (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * bound k (b + 6)

lemma one_le_ratio (x : ℕ) : 1 ≤ ratio x := by
  unfold ratio
  have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

lemma ratio_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  unfold ratio
  gcongr

lemma one_le_bound (k b : ℕ) : 1 ≤ bound k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_ratio _) (ih _)

lemma prod_le_bound (k : ℕ) (s : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hcard : s.card ≤ k) (hmin : ∀ q ∈ s, b ≤ q)
    (hmod : ∀ q ∈ s, q % 6 = 1) :
    ∏ q ∈ s, ratio q ≤ bound k b := by
  induction k generalizing s b with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hs, bound]
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using one_le_bound (k + 1) b
    let q := s.min' hs
    have hq : q ∈ s := s.min'_mem hs
    have hbq := hmin q hq
    have hmq := hmod q hq
    have htail := ih (s.erase q) (b + 6) (by omega)
      (by rw [Finset.card_erase_of_mem hq]; omega)
      (fun r hr => by
        have hrs := Finset.mem_of_mem_erase hr
        have hle : q ≤ r := s.min'_le r hrs
        have hne := Finset.ne_of_mem_erase hr
        have hmr := hmod r hrs
        omega)
      (fun r hr => hmod r (Finset.mem_of_mem_erase hr))
    rw [← Finset.mul_prod_erase s ratio hq, bound]
    exact mul_le_mul (ratio_anti hb hbq) htail
      (Finset.prod_nonneg fun x _ => (zero_le_one.trans (one_le_ratio x)))
      (zero_le_one.trans (one_le_ratio b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma finite_bound : ∀ i : Fin 24,
    ratio (2 ^ (2 * (i.val + 1))) * bound (2 * (i.val + 1) + 1) 7 < 2 := by
  decide +kernel

end FreiBound

open FreiBound
open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41.H1 := by
  intro n hn h3
  let q (p : ℕ) := p ^ n.factorization p
  have hself : ∏ p ∈ n.primeFactors, q p = n := prod_primeFactors_pow_self hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + q p) = 2 * n := prod_eq_two_mul hn
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hqgt (p : ℕ) (hp : p ∈ n.primeFactors) : 1 < q p :=
    one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt (hexp p hp).ne'
  have h3mul : ¬ 3 ∣ 2 * n := fun hd =>
    (Nat.prime_three.dvd_mul.mp hd).elim (by decide : ¬ 3 ∣ 2) h3
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) : q p % 3 = 1 := by
    have hdq : q p ∣ n := hself ▸ Finset.dvd_prod_of_mem q hp
    have hds : 1 + q p ∣ 2 * n := hprod ▸ Finset.dvd_prod_of_mem (fun p => 1 + q p) hp
    have h0 : ¬ 3 ∣ q p := fun hd => h3 (hd.trans hdq)
    have h1 : ¬ 3 ∣ 1 + q p := fun hd => h3mul (hd.trans hds)
    omega
  have hrat : ∏ p ∈ n.primeFactors, ratio (q p) = 2 := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((1 + q p : ℕ) : ℚ) / (q p : ℚ) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpos := hqgt p hp
        have hne : (q p : ℚ) ≠ 0 := by exact_mod_cast (by omega : q p ≠ 0)
        simp [ratio, add_div, hne, add_comm]
      _ = 2 := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hprod, hself]
        have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
        push_cast
        field_simp
  let P := n.primeFactors.erase 2
  let S := P.image q
  have hcard : S.card ≤ padicValNat 2 n + 1 := by
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_ne'] at hc
    exact Finset.card_image_le.trans hc
  have hprops (x : ℕ) (hx : x ∈ S) : 1 < x ∧ x % 6 = 1 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
    refine ⟨hqgt p hp', ?_⟩
    have ho : Odd (q p) := ((Nat.prime_of_mem_primeFactors hp').odd_of_ne_two hp2).pow
    have h2 := Nat.odd_iff.mp ho
    have hm := hmod p hp'
    have h62 := Nat.mod_mod_of_dvd (q p) (by decide : 2 ∣ 6)
    have h63 := Nat.mod_mod_of_dvd (q p) (by decide : 3 ∣ 6)
    omega
  have hinj : Set.InjOn q P := by
    intro p hp r hr he
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hr')
      (hexp p hp').ne' (hexp r hr').ne' he).1
  have hodd : ∏ p ∈ P, ratio (q p) ≤ bound (padicValNat 2 n + 1) 7 := by
    have h := prod_le_bound _ S 7 (by decide) hcard
      (fun x hx => by obtain ⟨hg, hm⟩ := hprops x hx; omega)
      (fun x hx => (hprops x hx).2)
    simpa only [S, Finset.prod_image hinj] using h
  by_cases htwo : 2 ∈ n.primeFactors
  · have heq : n.factorization 2 = padicValNat 2 n := n.factorization_def Nat.prime_two
    have hm : 2 ^ padicValNat 2 n % 3 = 1 := by simpa only [q, heq] using hmod 2 htwo
    have heven : Even (padicValNat 2 n) := by
      by_contra h
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hm
      norm_num at hm
    refine ⟨heven, ?_, fun p hp _ => hmod p hp⟩
    by_contra! hlt
    have hpos := hexp 2 htwo
    obtain ⟨k, hk⟩ := heven
    let i : Fin 24 := ⟨k - 1, by omega⟩
    have ha : 2 * (i.val + 1) = padicValNat 2 n := by dsimp [i]; omega
    have hlt2 := finite_bound i
    rw [ha] at hlt2
    have hbal := Finset.mul_prod_erase n.primeFactors (fun p => ratio (q p)) htwo
    rw [hrat] at hbal
    change ratio (2 ^ n.factorization 2) * (∏ p ∈ P, ratio (q p)) = 2 at hbal
    rw [heq] at hbal
    have hle := mul_le_mul_of_nonneg_left hodd (zero_le_one.trans (one_le_ratio (2 ^ padicValNat 2 n)))
    linarith
  · have hd : ¬ 2 ∣ n := fun h => htwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.2.ne'⟩)
    have hz := padicValNat.eq_zero_of_not_dvd hd
    rw [show P = n.primeFactors from Finset.erase_eq_of_notMem htwo, hrat, hz] at hodd
    exact False.elim ((by decide +kernel : ¬ (2 ≤ bound (0 + 1) 7)) hodd)

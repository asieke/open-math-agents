import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41

/-! The odd prime powers of a unitary perfect number prime to 3 lie in
the progression starting at 7 with step 6. Bounding their product of
successor-to-power ratios gives the lower bound on the exponent of 2. -/

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1 (two_component_dvd)

namespace OMA.FreiBound

open scoped BigOperators

/-- The product of the first `m` terms starting at `b` with step 6. -/
def spacedProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, b => b * spacedProduct m (b + 6)

lemma spacedProduct_mono (m : ℕ) {b c : ℕ} (h : b ≤ c) :
    spacedProduct m b ≤ spacedProduct m c := by
  induction m generalizing b c with
  | zero => rfl
  | succ m ih =>
    exact Nat.mul_le_mul h (ih (Nat.add_le_add_right h 6))

/-- Compare the smallest remaining value to `b` and advance the progression by 6. -/
lemma oddProductBound (Q : ℕ → ℕ) (m : ℕ) (S : Finset ℕ) (b : ℕ)
    (hc : S.card ≤ m) (hi : Set.InjOn Q S)
    (hr : ∀ p ∈ S, b ≤ Q p ∧ Q p % 6 = b % 6) :
    (∏ p ∈ S, (1 + Q p)) * spacedProduct m b ≤
      (∏ p ∈ S, Q p) * spacedProduct m (b + 1) := by
  induction m generalizing S b with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hS, spacedProduct]
  | succ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.prod_empty, one_mul] using
        (spacedProduct_mono (m + 1) (Nat.le_succ b))
    obtain ⟨p, hp, hmin⟩ := S.exists_min_image Q hne
    have hpval := hr p hp
    have hcard : (S.erase p).card ≤ m := by
      rw [Finset.card_erase_of_mem hp]
      omega
    have hrest := ih (S.erase p) (b + 6) hcard (hi.mono (Finset.erase_subset p S)) (by
      intro q hq
      have hqS := Finset.mem_of_mem_erase hq
      have hqval := hr q hqS
      have hlt : Q p < Q q := lt_of_le_of_ne (hmin q hqS) (fun he =>
        (Finset.ne_of_mem_erase hq) (hi hp hqS he).symm)
      constructor <;> omega)
    have hfactor : (1 + Q p) * b ≤ Q p * (b + 1) := by nlinarith only [hpval.1]
    rw [← Finset.mul_prod_erase S (fun x => 1 + Q x) hp,
      ← Finset.mul_prod_erase S Q hp]
    simp only [spacedProduct]
    calc
      _ = ((1 + Q p) * b) * ((∏ x ∈ S.erase p, (1 + Q x)) * spacedProduct m (b + 6)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul hfactor hrest
      _ = _ := by rw [show b + 6 + 1 = b + 1 + 6 by omega]; ac_rfl

set_option maxRecDepth 4096 in
lemma smallProducts :
    ∀ i : Fin 24, let a := 2 * (i.val + 1)
      (1 + 2 ^ a) * spacedProduct (a + 1) 8 <
        (2 * 2 ^ a) * spacedProduct (a + 1) 7 := by
  decide +kernel

lemma componentMod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  let q := p ^ n.factorization p
  have hq : q ∣ n := Nat.ordProj_dvd n p
  have hs : 1 + q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp
  have h0 : ¬ 3 ∣ q := fun h => h3 (h.trans hq)
  have h1 : ¬ 3 ∣ 1 + q := by
    intro h
    have := h.trans hs
    omega
  change q % 3 = 1
  omega

end OMA.FreiBound

open OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  have heven : Even a := by
    rw [Nat.even_iff]
    by_contra h
    exact h3 ((three_dvd_two_pow_add_one (m := a) (by omega)).trans (two_component_dvd hn))
  refine ⟨heven, ?_, fun p hp _ => componentMod hn h3 p hp⟩
  change 50 ≤ a
  by_contra! hlt
  have hd := two_dvd_of_isUnitaryPerfect hn
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
  have hv (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have ha : 0 < a := by
    rw [show a = n.factorization 2 from (Nat.factorization_def n Nat.prime_two).symm]
    exact hv 2 htwo
  have hsmall : (1 + 2 ^ a) * spacedProduct (a + 1) 8 <
      (2 * 2 ^ a) * spacedProduct (a + 1) 7 := by
    obtain ⟨k, hk⟩ := heven
    have hi : k - 1 < 24 := by omega
    have he : 2 * ((k - 1) + 1) = a := by omega
    simpa only [he] using smallProducts ⟨k - 1, hi⟩
  let S := n.primeFactors.erase 2
  let Q := fun p : ℕ => p ^ n.factorization p
  have hmem {p : ℕ} (hp : p ∈ S) : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
  have hinj : Set.InjOn Q S := by
    intro p hp r hr he
    exact ((Nat.prime_of_mem_primeFactors (hmem hp)).pow_inj'
      (Nat.prime_of_mem_primeFactors (hmem hr)) (hv p (hmem hp)).ne' (hv r (hmem hr)).ne' he).1
  have hbound := oddProductBound Q (a + 1) S 7 (by
    simpa only [Finset.filter_ne'] using card_odd_primeFactors_le hn) hinj (by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors (hmem hp)
      have hodd := Nat.odd_iff.mp ((hprime.odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
        (n := n.factorization p))
      have hmod := componentMod hn h3 p (hmem hp)
      have hgt := one_lt_pow' hprime.one_lt (hv p (hmem hp)).ne'
      dsimp only [Q]
      constructor <;> omega)
  have hQtwo : Q 2 = 2 ^ a := by simp only [Q, a, Nat.factorization_def n Nat.prime_two]
  have hplus : (1 + 2 ^ a) * (∏ p ∈ S, (1 + Q p)) = 2 * n := by
    rw [← hQtwo]
    exact (Finset.mul_prod_erase _ (fun x => 1 + Q x) htwo).trans (prod_eq_two_mul hn)
  have hself : 2 ^ a * (∏ p ∈ S, Q p) = n := by
    rw [← hQtwo]
    exact (Finset.mul_prod_erase _ Q htwo).trans (prod_primeFactors_pow_self hn.2.ne')
  have hpos : 0 < ∏ p ∈ S, Q p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hmem hp)).pos _
  have hle := Nat.mul_le_mul_left (1 + 2 ^ a) hbound
  rw [← Nat.mul_assoc, hplus, ← hself] at hle
  have hlt' := Nat.mul_lt_mul_of_pos_right hsmall hpos
  nlinarith only [hle, hlt']

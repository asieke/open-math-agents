import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41

/-! A product bound for unitary perfect numbers coprime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.FreiBound

-- Product of k consecutive terms in the progression starting at b, of step six.
def progression (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => b * progression (b + 6) k

lemma progression_mono {b c : ℕ} (h : b ≤ c) (k : ℕ) :
    progression b k ≤ progression c k := by
  induction k generalizing b c with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul h (ih (by omega))

-- Removing the least remaining prime power increases the lower bound by six.
lemma bound_product (f : ℕ → ℕ) (k : ℕ) (s : Finset ℕ) (b : ℕ)
    (hc : s.card ≤ k) (hinj : Set.InjOn f (s : Set ℕ))
    (hvals : ∀ p ∈ s, b ≤ f p ∧ f p % 6 = 1) :
    (∏ p ∈ s, (1 + f p)) * progression b k ≤
      (∏ p ∈ s, f p) * progression (b + 1) k := by
  induction k generalizing s b with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, progression]
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.prod_empty, one_mul] using
        progression_mono (b := b) (c := b + 1) (by omega) (k + 1)
    obtain ⟨p, hp, hmin⟩ := s.exists_min_image f hne
    have hcard : (s.erase p).card ≤ k := by
      rw [Finset.card_erase_of_mem hp]
      omega
    have htail := ih (s.erase p) (b + 6) hcard
      (hinj.mono (Finset.erase_subset p s))
      (fun q hq => by
        have hqs := Finset.mem_of_mem_erase hq
        have hqp := Finset.ne_of_mem_erase hq
        have hne' : f q ≠ f p := fun h => hqp (hinj hqs hp h)
        have hm := hmin q hqs
        obtain ⟨hbp, hpm⟩ := hvals p hp
        obtain ⟨_, hqm⟩ := hvals q hqs
        exact ⟨by omega, hqm⟩)
    have hfirst : (1 + f p) * b ≤ f p * (b + 1) := by
      have := (hvals p hp).1
      simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one, Nat.mul_comm (f p) b]
      omega
    rw [← Finset.mul_prod_erase s _ hp, ← Finset.mul_prod_erase s f hp]
    simp only [progression]
    convert Nat.mul_le_mul hfirst htail using 1 <;> ring

set_option maxRecDepth 4096 in
lemma small_exponent (a : Fin 50) (h : 0 < a.val) (he : Even a.val) :
    (1 + 2 ^ a.val) * progression 8 (a.val + 1) <
      (2 * 2 ^ a.val) * progression 7 (a.val + 1) := by
  have table : ∀ i : Fin 25, 0 < i.val →
      (1 + 2 ^ (2 * i.val)) * progression 8 (2 * i.val + 1) <
        (2 * 2 ^ (2 * i.val)) * progression 7 (2 * i.val + 1) := by
    decide +kernel
  obtain ⟨d, hd⟩ := he
  have hd' : a.val = 2 * d := by omega
  have had := a.isLt
  simpa only [hd'] using table ⟨d, by omega⟩ (by simp; omega)

end OMA.FreiBound

open OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  let f := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.erase 2
  let a := n.factorization 2
  have happ (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + f p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + f r) hp
  have hn3 : ¬ 3 ∣ 2 * n := fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide) h3
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) : f p % 3 = 1 := by
    have h0 : ¬ 3 ∣ f p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
    have h1 : ¬ 3 ∣ 1 + f p := fun h => hn3 (h.trans (happ p hp))
    omega
  have heven : Even a := by
    apply Nat.even_iff.mpr
    by_contra bad
    have h := three_dvd_two_pow_add_one (m := a) (by omega)
    rw [add_comm] at h
    exact hn3 (h.trans (happ 2 h2mem))
  rw [← Nat.factorization_def n Nat.prime_two]
  refine ⟨heven, ?_, fun p hp _ => hmod p hp⟩
  change 50 ≤ a
  by_contra hsmall
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp)
  have hodd (p : ℕ) (hp : p ∈ s) : Odd (f p) :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
      (Finset.ne_of_mem_erase hp)).pow
  have hprod := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase _ _ h2mem] at hprod hself
  change (1 + 2 ^ a) * (∏ p ∈ s, (1 + f p)) = 2 * n at hprod
  change 2 ^ a * (∏ p ∈ s, f p) = n at hself
  have hdiv : 2 ^ s.card ∣ 2 * n := by
    rw [← hprod]
    apply dvd_mul_of_dvd_right
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [add_comm]
    exact even_iff_two_dvd.mp (hodd p hp).add_one
  have hcard := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp hdiv
  rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply, Nat.prime_two.factorization_self] at hcard
  have hbound := bound_product f (a + 1) s 7 (by simpa [a, Nat.add_comm] using hcard)
    (by
      intro p hp q hq heq
      have hp' := Finset.mem_of_mem_erase hp
      have hq' := Finset.mem_of_mem_erase hq
      exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hq')
        (hexp p hp') (hexp q hq') heq).1)
    (by
      intro p hp
      have hp' := Finset.mem_of_mem_erase hp
      have ho := Nat.odd_iff.mp (hodd p hp)
      have hm := hmod p hp'
      have hgt : 1 < f p := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp').one_lt (hexp p hp')
      exact ⟨by omega, by omega⟩)
  have ha : 0 < a := Nat.pos_of_ne_zero (hexp 2 h2mem)
  have hnum := small_exponent ⟨a, by omega⟩ ha heven
  change (1 + 2 ^ a) * progression 8 (a + 1) < (2 * 2 ^ a) * progression 7 (a + 1) at hnum
  have hpositive : 0 < ∏ p ∈ s, f p := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  have hle := Nat.mul_le_mul_left (1 + 2 ^ a) hbound
  rw [← Nat.mul_assoc, hprod, ← hself] at hle
  have hlt := Nat.mul_lt_mul_of_pos_left hnum hpositive
  apply (not_lt_of_ge hle)
  simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hlt

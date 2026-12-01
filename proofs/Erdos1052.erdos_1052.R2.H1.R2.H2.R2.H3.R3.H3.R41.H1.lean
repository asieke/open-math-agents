import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41

/-! Proof of hypothesis H1 of the stated reduction step: a unitary perfect
number prime to 3 has even 2-adic exponent at least 50, and every odd prime
power exactly dividing it is congruent to 1 modulo 3. -/

theorem aux_prod_bound_1052 (Q : Finset ℕ) (L : ℕ)
    (h : ∀ q ∈ Q, q % 6 = 1 ∧ 6 * L + 1 ≤ q) :
    (∏ q ∈ Q, (1 + (q : ℚ)⁻¹)) ≤
      ∏ i ∈ Finset.range Q.card, (1 + ((6 * (L + i) + 1 : ℕ) : ℚ)⁻¹) := by
  induction Q using Finset.strongInduction generalizing L with
  | H Q ih =>
    by_cases hne : Q.Nonempty
    · let p := Q.min' hne
      have hp : p ∈ Q := Finset.min'_mem Q hne
      obtain ⟨hp6, hpL⟩ := h p hp
      have hp_eq : p = 6 * (p / 6) + 1 := by omega
      set m := p / 6 with hm
      have hmL : L ≤ m := by omega
      have hrest_prop : ∀ q ∈ Q.erase p, q % 6 = 1 ∧ 6 * (m + 1) + 1 ≤ q := by
        intro q hq
        obtain ⟨hqne, hqQ⟩ := Finset.mem_erase.mp hq
        have hq6 := (h q hqQ).1
        have hpq : p ≤ q := Finset.min'_le Q q hqQ
        refine ⟨hq6, by omega⟩
      have hrest := ih (Q.erase p) (Finset.erase_ssubset hp) (m + 1) hrest_prop
      have hcard : (Q.erase p).card + 1 = Q.card := by
        rw [Finset.card_erase_of_mem hp]
        have : 0 < Q.card := Finset.card_pos.mpr hne
        omega
      have hfactor : (0 : ℚ) ≤ 1 + (p : ℚ)⁻¹ := by positivity
      have step1 : (∏ q ∈ Q, (1 + (q : ℚ)⁻¹)) ≤
          (1 + (p : ℚ)⁻¹) *
            ∏ i ∈ Finset.range (Q.erase p).card, (1 + ((6 * ((m + 1) + i) + 1 : ℕ) : ℚ)⁻¹) := by
        rw [← Finset.mul_prod_erase Q (fun q => 1 + (q : ℚ)⁻¹) hp]
        exact mul_le_mul_of_nonneg_left hrest hfactor
      have hpfactor : (1 + (p : ℚ)⁻¹) = 1 + ((6 * (m + 0) + 1 : ℕ) : ℚ)⁻¹ := by
        rw [hp_eq]
        simp [hm]
      have step2 : (1 + (p : ℚ)⁻¹) *
            (∏ i ∈ Finset.range (Q.erase p).card, (1 + ((6 * ((m + 1) + i) + 1 : ℕ) : ℚ)⁻¹)) =
          ∏ i ∈ Finset.range Q.card, (1 + ((6 * (m + i) + 1 : ℕ) : ℚ)⁻¹) := by
        have e1 : (∏ i ∈ Finset.range (Q.erase p).card,
              (1 + ((6 * ((m + 1) + i) + 1 : ℕ) : ℚ)⁻¹)) =
            ∏ i ∈ Finset.range (Q.erase p).card, (1 + ((6 * (m + (i + 1)) + 1 : ℕ) : ℚ)⁻¹) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [show (m + 1) + i = m + (i + 1) by ring]
        have key : (∏ i ∈ Finset.range ((Q.erase p).card + 1),
              (1 + ((6 * (m + i) + 1 : ℕ) : ℚ)⁻¹)) =
            (∏ i ∈ Finset.range (Q.erase p).card, (1 + ((6 * (m + (i + 1)) + 1 : ℕ) : ℚ)⁻¹)) *
              (1 + ((6 * (m + 0) + 1 : ℕ) : ℚ)⁻¹) :=
          Finset.prod_range_succ' _ _
        rw [hpfactor, e1, mul_comm (1 + ((6 * (m + 0) + 1 : ℕ) : ℚ)⁻¹), ← key, hcard]
      have step3 : (∏ i ∈ Finset.range Q.card, (1 + ((6 * (m + i) + 1 : ℕ) : ℚ)⁻¹)) ≤
          ∏ i ∈ Finset.range Q.card, (1 + ((6 * (L + i) + 1 : ℕ) : ℚ)⁻¹) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        have hle : ((6 * (L + i) + 1 : ℕ) : ℚ) ≤ ((6 * (m + i) + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hmL i)) 1
        have hpos : (0 : ℚ) < ((6 * (L + i) + 1 : ℕ) : ℚ) := by positivity
        exact add_le_add le_rfl (inv_anti₀ hpos hle)
      exact step1.trans (step2.le.trans step3)
    · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he]

theorem aux_numeric_1052 :
    ∀ m ∈ Finset.Icc 1 24,
      (1 + ((2 : ℚ) ^ (2 * m))⁻¹) *
        (∏ i ∈ Finset.range (2 * m + 1), (1 + ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹)) < 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41.H1 := by
  intro n hn h3n
  have hnpos : 0 < n := hn.2
  obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hpow : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  -- each exact prime power is 1 mod 3
  have hmod1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hqdvd : p ^ n.factorization p ∣ n := by
      have h := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
      rwa [hpow] at h
    have h1dvd : (1 + p ^ n.factorization p) ∣ 2 * n := by
      have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
      rwa [hsum] at h
    have hq3 : p ^ n.factorization p % 3 ≠ 0 := by
      intro h
      exact h3n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hqdvd)
    have h13 : (1 + p ^ n.factorization p) % 3 ≠ 0 := by
      intro h
      have h32 : 3 ∣ 2 * n := dvd_trans (Nat.dvd_of_mod_eq_zero h) h1dvd
      rcases Nat.prime_three.dvd_mul.mp h32 with h' | h'
      · norm_num at h'
      · exact h3n h'
    omega
  -- the exponent of 2 is even
  have heven : Even (padicValNat 2 n) := by
    by_cases ha0 : padicValNat 2 n = 0
    · rw [ha0]
      exact ⟨0, rfl⟩
    · have h2mem : 2 ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
        exact ha0
      have h2mod : 2 ^ padicValNat 2 n % 3 = 1 := by
        have h := hmod1 2 h2mem
        rwa [hfac2] at h
      by_contra hne
      have hodd : Odd (padicValNat 2 n) := Nat.not_even_iff_odd.mp hne
      obtain ⟨t, ht⟩ := hodd
      have h4 : (4 : ℕ) ^ t % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hexp : (2 : ℕ) ^ padicValNat 2 n = 4 ^ t * 2 := by
        rw [ht, pow_add, pow_mul]
        norm_num
      rw [hexp, Nat.mul_mod, h4] at h2mod
      norm_num at h2mod
  refine ⟨heven, ?_, fun p hp _ => hmod1 p hp⟩
  by_contra hlt
  -- the odd prime factors
  set T := n.primeFactors.erase 2 with hT
  have hTsub : T ⊆ n.primeFactors := Finset.erase_subset 2 _
  have hTprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hp2, hm⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hm
    exact ⟨hpr, hp2, hpr.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hm)⟩
  -- count bound: card T ≤ a + 1
  have hkle : T.card ≤ padicValNat 2 n + 1 := by
    have hstep : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      rw [add_comm, ← even_iff_two_dvd]
      exact ((hTprime p hp).1.odd_of_ne_two (hTprime p hp).2.1).pow.add_one
    have h2k : 2 ^ T.card ∣ 2 * n :=
      hsum ▸ hstep.trans (Finset.prod_dvd_prod_of_subset T n.primeFactors _ hTsub)
    have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by norm_num : (2:ℕ) ≠ 0))
      (Nat.mul_ne_zero (by norm_num) hnpos.ne')).mpr h2k 2
    have hleft : (2 ^ T.card).factorization 2 = T.card := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hright : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
      rw [Nat.factorization_mul (by norm_num) hnpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, hfac2]
    rw [hleft, hright] at hh
    omega
  -- ratio equals 2
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast hpow
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    field_simp
  -- bound the odd part of the ratio
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) T := by
    intro p hp q hq he
    have h1 := Nat.primeFactors_prime_pow (hTprime p hp).2.2.ne' (hTprime p hp).1
    have h2 := Nat.primeFactors_prime_pow (hTprime q hq).2.2.ne' (hTprime q hq).1
    change p ^ n.factorization p = q ^ n.factorization q at he
    rw [he, h2] at h1
    exact (Finset.singleton_inj.mp h1).symm
  have hPPeq : (∏ p ∈ T, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ∏ q ∈ T.image (fun p => p ^ n.factorization p), (1 + (q : ℚ)⁻¹) := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun p _ => by push_cast; ring_nf
  have hQprop : ∀ q ∈ T.image (fun p => p ^ n.factorization p), q % 6 = 1 ∧ 6 * 1 + 1 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hh := hTprime p hp
    have hqodd : Odd (p ^ n.factorization p) := (hh.1.odd_of_ne_two hh.2.1).pow
    have hq3 : p ^ n.factorization p % 3 = 1 := hmod1 p (hTsub hp)
    have hq2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hqodd
    have hge : p ≤ p ^ n.factorization p :=
      Nat.le_of_dvd (pow_pos hh.1.pos _) (dvd_pow_self p hh.2.2.ne')
    have hp3 : 3 ≤ p := by
      have := hh.1.two_le
      omega
    constructor <;> omega
  have hPP : (∏ p ∈ T, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤
      ∏ i ∈ Finset.range (padicValNat 2 n + 1), (1 + ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹) := by
    have hb := aux_prod_bound_1052 (T.image (fun p => p ^ n.factorization p)) 1 hQprop
    rw [Finset.card_image_of_injOn hinj] at hb
    have hmono : (∏ i ∈ Finset.range T.card, (1 + ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹)) ≤
        ∏ i ∈ Finset.range (padicValNat 2 n + 1), (1 + ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹) := by
      refine Finset.prod_le_prod_of_subset_of_one_le
        (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hkle))
        (fun i _ => by positivity) fun i _ _ => ?_
      have : (0 : ℚ) ≤ ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹ := by positivity
      linarith
    exact hPPeq.le.trans (hb.trans hmono)
  -- finish by cases on a = 0
  by_cases ha0 : padicValNat 2 n = 0
  · have h2nmem : 2 ∉ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
      exact not_not_intro ha0
    have hTeq : T = n.primeFactors := Finset.erase_eq_of_notMem h2nmem
    rw [ha0] at hPP
    have hG : (∏ i ∈ Finset.range (0 + 1), (1 + ((6 * (1 + i) + 1 : ℕ) : ℚ)⁻¹)) = 8 / 7 := by
      norm_num [Finset.prod_range_succ]
    rw [hG, hTeq] at hPP
    linarith
  · have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
      exact ha0
    rw [← Finset.mul_prod_erase n.primeFactors
      (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem] at hratio
    have hsplit : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
        (∏ p ∈ T, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
      have h := hratio
      rw [hfac2] at h
      push_cast at h
      exact h
    obtain ⟨m, hm⟩ := heven
    have hm2 : padicValNat 2 n = 2 * m := by omega
    have hmIcc : m ∈ Finset.Icc 1 24 := by
      rw [Finset.mem_Icc]
      omega
    have hnum2 := aux_numeric_1052 m hmIcc
    have hfactorpos : (0 : ℚ) ≤ 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    have hle2 := mul_le_mul_of_nonneg_left hPP hfactorpos
    rw [hm2] at hsplit hle2
    linarith

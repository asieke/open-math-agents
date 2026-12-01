import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41
import Mathlib

open Finset Nat

lemma fact_prod_apply {n q : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod]
  · rw [Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, (p ^ n.factorization p).factorization q =
        if p = q then n.factorization p else 0 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
      rw [Nat.factorization_pow, hpp.factorization]
      simp [Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_ite_eq' S q (fun p => n.factorization p)
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    exact pow_ne_zero _ hpp.ne_zero

lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hn0pos⟩ := hn
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn0pos
  -- forward data
  have fwd : ∀ d : ℕ, d ∣ n → d ≠ 0 → Nat.Coprime d (n / d) →
      ∃ S ∈ n.primeFactors.powerset, ∏ p ∈ S, p ^ n.factorization p = d := by
    intro d hdvd hd0 hcop
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdvd, hn0⟩
    · have hfact : ∀ p ∈ d.primeFactors, d.factorization p = n.factorization p := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
        have hle : d.factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd hd0 hn0).mpr hdvd p
        by_contra hne
        have hlt : d.factorization p < n.factorization p := lt_of_le_of_ne hle hne
        have hdivfact : (n / d).factorization p = n.factorization p - d.factorization p := by
          rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
        have hpos : 0 < (n / d).factorization p := by rw [hdivfact]; omega
        have hpdiv : p ∣ n / d := by
          by_contra hnd
          have := Nat.factorization_eq_zero_of_not_dvd hnd (n := n / d) (p := p)
          omega
        have hgcd : p ∣ d.gcd (n / d) := Nat.dvd_gcd hpd hpdiv
        rw [Nat.Coprime] at hcop
        rw [hcop] at hgcd
        have : p = 1 := Nat.eq_one_of_dvd_one hgcd
        exact hpp.ne_one this
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [hfact p hp]
        _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  -- backward data
  have bwd : ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      (∏ p ∈ S, p ^ n.factorization p) ∣ n ∧
      (∏ p ∈ S, p ^ n.factorization p) ≠ 0 ∧
      Nat.Coprime (∏ p ∈ S, p ^ n.factorization p) (n / ∏ p ∈ S, p ^ n.factorization p) := by
    intro S hS
    set d := ∏ p ∈ S, p ^ n.factorization p with hd_def
    have hd0 : d ≠ 0 := by
      rw [hd_def, Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
    have hdvd : d ∣ n := by
      rw [← Nat.factorization_le_iff_dvd hd0 hn0]
      intro q
      rw [hd_def, fact_prod_apply hS]
      split <;> simp_all
    have hnd0 : n / d ≠ 0 := by
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0pos hdvd) (Nat.pos_of_ne_zero hd0)
      omega
    refine ⟨hdvd, hd0, ?_⟩
    apply Nat.coprime_of_dvd
    intro k hk hk_d hk_nd
    -- k divides d, derive k in S
    have hkS : k ∈ S := by
      by_contra hkS
      have h1 : d.factorization k = 0 := by
        rw [hd_def, fact_prod_apply hS]
        simp [hkS]
      have h2 : ¬ k ∣ d := by
        have h := (Nat.factorization_eq_zero_iff d k).mp h1
        rcases h with h | h | h
        · exact absurd hk h
        · exact h
        · exact absurd h hd0
      exact h2 hk_d
    have hdf : d.factorization k = n.factorization k := by
      rw [hd_def, fact_prod_apply hS]
      simp [hkS]
    have hndf : (n / d).factorization k = 0 := by
      have h : (n / d).factorization k = n.factorization k - d.factorization k := by
        rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
      rw [h, hdf]
      simp
    have h2 : ¬ k ∣ n / d := by
      have h := (Nat.factorization_eq_zero_iff (n / d) k).mp hndf
      rcases h with h | h | h
      · exact absurd hk h
      · exact h
      · exact absurd h hnd0
    exact h2 hk_nd
  -- finset equality
  have hset : insert n (Erdos1052.properUnitaryDivisors n) =
      n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p ^ n.factorization p) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_insert] at hd
      rcases hd with hdn | hd
      · have hdvd : d ∣ n := by rw [hdn]
        have hd0 : d ≠ 0 := by rw [hdn]; exact hn0
        have hcop : Nat.Coprime d (n / d) := by
          rw [hdn, Nat.div_self hn0pos]
          exact Nat.coprime_one_right n
        obtain ⟨S, hS, hprod⟩ := fwd d hdvd hd0 hcop
        exact Finset.mem_image.mpr ⟨S, hS, hprod⟩
      · have hdmem : d ∈ Erdos1052.properUnitaryDivisors n := hd
        unfold Erdos1052.properUnitaryDivisors at hdmem
        rw [Finset.mem_filter] at hdmem
        obtain ⟨hico, hdvd, hcop⟩ := hdmem
        rw [Finset.mem_Ico] at hico
        obtain ⟨S, hS, hprod⟩ := fwd d hdvd (by omega) hcop
        exact Finset.mem_image.mpr ⟨S, hS, hprod⟩
    · intro hd
      rw [Finset.mem_image] at hd
      obtain ⟨S, hS, rfl⟩ := hd
      rw [Finset.mem_powerset] at hS
      obtain ⟨hdvd, hd0, hcop⟩ := bwd S hS
      by_cases hdn : (∏ p ∈ S, p ^ n.factorization p) = n
      · exact Finset.mem_insert.mpr (Or.inl hdn)
      · apply Finset.mem_insert.mpr
        right
        unfold Erdos1052.properUnitaryDivisors
        rw [Finset.mem_filter]
        refine ⟨?_, hdvd, hcop⟩
        rw [Finset.mem_Ico]
        have hpos : 0 < ∏ p ∈ S, p ^ n.factorization p := Nat.pos_of_ne_zero hd0
        have hle : ∏ p ∈ S, p ^ n.factorization p ≤ n := Nat.le_of_dvd hn0pos hdvd
        constructor <;> omega
  -- sums
  have hn_notin : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro h
    unfold Erdos1052.properUnitaryDivisors at h
    rw [Finset.mem_filter, Finset.mem_Ico] at h
    omega
  have hsumA : ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = 2 * n := by
    rw [Finset.sum_insert hn_notin, hsum]
    ring
  have hinj : Set.InjOn (fun S => ∏ p ∈ S, p ^ n.factorization p) n.primeFactors.powerset := by
    intro S hS T hT heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
    ext q
    have hqeq : (if q ∈ S then n.factorization q else 0) = (if q ∈ T then n.factorization q else 0) := by
      have h := congrArg (fun m : ℕ => m.factorization q) heq
      rw [fact_prod_apply hS, fact_prod_apply hT] at h
      exact h
    constructor
    · intro hqS
      by_contra hqT
      have hne : n.factorization q ≠ 0 := by
        have : q ∈ n.factorization.support := by
          rw [Nat.support_factorization]
          exact hS hqS
        exact Finsupp.mem_support_iff.mp this
      simp [hqS, hqT] at hqeq
      exact hne hqeq
    · intro hqT
      by_contra hqS
      have hne : n.factorization q ≠ 0 := by
        have : q ∈ n.factorization.support := by
          rw [Nat.support_factorization]
          exact hT hqT
        exact Finsupp.mem_support_iff.mp this
      simp [hqS, hqT] at hqeq
      exact hne hqeq.symm
  have hsumB : ∑ d ∈ n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p ^ n.factorization p), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.sum_image]
    · have h := Finset.prod_add (fun p => p ^ n.factorization p) (fun _ => 1) n.primeFactors
      simp only [Finset.prod_const_one, mul_one] at h
      rw [← h]
      apply Finset.prod_congr rfl
      intro p hp
      ring
    · intro S hS T hT heq
      exact hinj (Finset.mem_coe.mpr hS) (Finset.mem_coe.mpr hT) heq
  rw [← hsumB, ← hset]
  exact hsumA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := (Nat.mem_primeFactors.mp hP).2.1
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hP).2.2
  have hprod := prod_eq_two_mul hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hPdvd 2
  obtain ⟨r, hr, hr_dvd⟩ := (Prime.dvd_finsetProd_iff hPprime.prime (fun p => 1 + p ^ n.factorization p)).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfact : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfact, add_comm] at hr_dvd
    exact hr_dvd
  · right
    refine ⟨r, hr, hr2, ?_, hr_dvd⟩
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have he_pos : 0 < n.factorization r := by
      have hne : n.factorization r ≠ 0 := by
        have hmem : r ∈ n.factorization.support := by
          rw [Nat.support_factorization]; exact hr
        exact Finsupp.mem_support_iff.mp hmem
      omega
    by_contra hlt2
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one] at hr_dvd
    -- hr_dvd : P ∣ 1 + r
    have hr_le_P : r ≤ P := hmax r hr
    obtain ⟨k, hk⟩ := hr_dvd
    -- hk : 1 + r = P * k
    have hk_pos : 0 < k := by
      rcases k with _ | k
      · simp at hk
      · omega
    have hk_le : k ≤ 1 := by
      by_contra hc
      have hc : 2 ≤ k := by omega
      have h2P : 2 * P ≤ P * k := by
        calc 2 * P = P * 2 := by ring
          _ ≤ P * k := Nat.mul_le_mul_left P hc
      have hPge : 2 ≤ P := hPprime.two_le
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    -- hk : 1 + r = P
    have hrodd : Odd r := Nat.Prime.odd_of_ne_two hrprime hr2
    obtain ⟨m, hm⟩ := hrodd
    -- P = r+1 even, r odd => P even
    have hPeven : Even P := by
      use m + 1
      omega
    rcases (Nat.Prime.eq_two_or_odd hPprime) with hP2 | hPodd
    · -- P=2, r=1 contradiction
      have : r = 1 := by omega
      exact hrprime.ne_one this
    · -- P %2 =1 and Even P contradiction
      obtain ⟨m2, hm2⟩ := hPeven
      omega

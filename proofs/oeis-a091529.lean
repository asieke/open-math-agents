import OMAStatements.S_oeis_a091529

namespace OMA.A091529H
open OMA.S_oeis_a091529

lemma prod_dvd_fact (x y M : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x + y ≤ M) :
    x * y ∣ M.factorial := by
  have h1 : x * y ∣ x.factorial * y.factorial :=
    Nat.mul_dvd_mul (Nat.dvd_factorial hx le_rfl) (Nat.dvd_factorial hy le_rfl)
  exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add x y).trans
    (Nat.factorial_dvd_factorial h))

lemma three_dvd (x y u v w : ℕ) (hx : 0 < x) (hy : 0 < y) (hq : 3 * (x + y) ≤ x * y)
    (hs : u + v + w + 2 = x * y) :
    x * y ∣ u.factorial * v.factorial * w.factorial := by
  have key : x + y ≤ u ∨ x + y ≤ v ∨ x + y ≤ w := by
    generalize x * y = q at hq hs
    omega
  rcases key with h | h | h
  · exact (prod_dvd_fact x y u hx hy h).trans
      ((Dvd.intro _ rfl : u.factorial ∣ u.factorial * v.factorial).trans
        (Dvd.intro _ rfl))
  · exact (prod_dvd_fact x y v hx hy h).trans
      ((Dvd.intro_left _ rfl : v.factorial ∣ u.factorial * v.factorial).trans
        (Dvd.intro _ rfl))
  · exact (prod_dvd_fact x y w hx hy h).trans (Dvd.intro_left _ rfl)

lemma term_dvd (x y n k j : ℕ) (hx : 5 ≤ x) (hy : 8 ≤ y) (hn : n + 1 = x * y)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) :
    (x * y) ∣ (k.factorial / j) * (n - k).factorial := by
  have hq : 3 * (x + y) ≤ x * y := by nlinarith
  have hfac : k.factorial / j = (j - 1).factorial * (k - j).factorial * k.choose j := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hjk
    have h2 : j.factorial = j * (j - 1).factorial := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [h2] at h1
    rw [← h1]
    rw [show k.choose j * (j * (j - 1).factorial) * (k - j).factorial
      = j * ((j - 1).factorial * (k - j).factorial * k.choose j) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [hfac]
  have h3 := three_dvd x y (j - 1) (k - j) (n - k) (by omega) (by omega) hq (by omega)
  calc x * y ∣ (j - 1).factorial * (k - j).factorial * (n - k).factorial := h3
    _ ∣ _ := ⟨k.choose j, by ring⟩

lemma residue_zero (n x y : ℕ) (hx : 5 ≤ x) (hy : 8 ≤ y) (hn : n + 1 = x * y) :
    residue n = 0 := by
  unfold residue
  rw [hn]
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_Icc] at hk hj
  exact term_dvd x y n k j hx hy hn hj.1 hj.2 hk.2

def SP (P : ℕ) : Finset ℕ := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)

def RP (P : ℕ) : ℕ := ∏ p ∈ SP P, p

lemma RP_pos (P : ℕ) : 0 < RP P := by
  unfold RP
  apply Finset.prod_pos
  intro p hp
  simp only [SP, Finset.mem_filter] at hp
  exact hp.2.1.pos

lemma bad_cases (P n : ℕ) (h : residue n ≠ 0) :
    n + 1 < 8 * (P + 1) ∨ Nat.Coprime (RP P) (n + 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨p, hp, hpR, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h2
  have hpS : p ∈ SP P := by
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpR
    have haS := ha
    simp only [SP, Finset.mem_filter] at haS
    have : p = a := (Nat.prime_dvd_prime_iff_eq hp haS.2.1).mp hpa
    rw [this]; exact ha
  simp only [SP, Finset.mem_filter, Finset.mem_range] at hpS
  obtain ⟨y, hy⟩ := hpn
  apply h
  apply residue_zero n p y hpS.2.2 _ hy
  by_contra hlt
  push Not at hlt
  have : p * y ≤ p * 7 := Nat.mul_le_mul_left _ (by omega)
  omega

lemma card_bound (P N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
      8 * ((P : ℝ) + 1) + (Nat.totient (RP P) : ℝ) * ((N : ℝ) / (RP P : ℝ) + 1) := by
  have hR := RP_pos P
  have hsub : (Finset.Icc 1 N).filter (fun n => residue n ≠ 0) ⊆
      ((Finset.Icc 1 N).filter (fun n => n + 1 < 8 * (P + 1))) ∪
      ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (RP P) (n + 1))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases bad_cases P n hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  have c1 : ((Finset.Icc 1 N).filter (fun n => n + 1 < 8 * (P + 1))).card ≤ 8 * (P + 1) := by
    calc _ ≤ (Finset.range (8 * (P + 1))).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
          omega
      _ = _ := Finset.card_range _
  have c2 : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (RP P) (n + 1))).card ≤
      Nat.totient (RP P) * (N / RP P + 1) := by
    calc _ ≤ ((Finset.Ico 2 (2 + N)).filter (fun x => Nat.Coprime (RP P) x)).card := by
          apply Finset.card_le_card_of_injOn (fun n => n + 1)
          · intro n hn
            simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
            simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
            exact ⟨⟨by omega, by omega⟩, hn.2⟩
          · intro a _ b _ hab
            simpa using hab
      _ ≤ _ := Nat.Ico_filter_coprime_le 2 N hR.ne'
  have c3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have c4 : ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
      8 * (P + 1) + Nat.totient (RP P) * (N / RP P + 1) := by omega
  have c5 : (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
      ((8 * (P + 1) + Nat.totient (RP P) * (N / RP P + 1) : ℕ) : ℝ) := by exact_mod_cast c4
  refine c5.trans ?_
  push_cast
  have : ((N / RP P : ℕ) : ℝ) ≤ (N : ℝ) / (RP P : ℝ) := Nat.cast_div_le
  have ht : (0 : ℝ) ≤ (Nat.totient (RP P) : ℝ) := Nat.cast_nonneg _
  nlinarith


lemma totient_RP (P : ℕ) :
    (Nat.totient (RP P) : ℝ) = (RP P : ℝ) * ∏ p ∈ SP P, (1 - ((p : ℝ))⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors (RP P)
  have hpf : (RP P).primeFactors = SP P := by
    unfold RP
    apply Nat.primeFactors_prod
    intro p hp
    simp only [SP, Finset.mem_filter] at hp
    exact hp.2.1
  rw [hpf] at h
  have h2 := congrArg (fun q : ℚ => (q : ℝ)) h
  simpa using h2

lemma totient_le (P : ℕ) :
    (Nat.totient (RP P) : ℝ) ≤ (RP P : ℝ) * Real.exp (-(∑ p ∈ SP P, ((p : ℝ))⁻¹)) := by
  rw [totient_RP]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    simp only [SP, Finset.mem_filter] at hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.1.one_lt.le
    have : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  · intro p hp
    exact Real.one_sub_le_exp_neg _

lemma not_summable_g : ¬ Summable (fun n : ℕ => if n.Prime ∧ 5 ≤ n then (1 : ℝ) / n else 0) := by
  intro hg
  have hh : Summable (fun n : ℕ => if n = 2 ∨ n = 3 then (1 : ℝ) / n else 0) := by
    apply summable_of_ne_finset_zero (s := {2, 3})
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp [hn]
  apply not_summable_one_div_on_primes
  have : Summable (fun n : ℕ => (if n.Prime ∧ 5 ≤ n then (1 : ℝ) / n else 0)
      + (if n = 2 ∨ n = 3 then (1 : ℝ) / n else 0)) := hg.add hh
  convert this using 1
  funext n
  simp only [Set.indicator, Set.mem_ofPred_eq]
  by_cases hp : n.Prime
  · have h23 : n = 2 ∨ n = 3 ∨ 5 ≤ n := by
      have := hp.two_le
      by_contra hcon
      have h4 : n = 4 := by omega
      subst h4
      norm_num at hp
    rcases h23 with h | h | h
    · subst h; norm_num
    · subst h; norm_num
    · have : ¬ (n = 2 ∨ n = 3) := by omega
      simp [hp, h, this]
  · have h23 : ¬ (n = 2 ∨ n = 3) := by
      rintro (h | h) <;> subst h <;> exact hp (by norm_num)
    simp [hp, h23]

lemma diverge (C : ℝ) : ∃ P : ℕ, C ≤ ∑ p ∈ SP P, ((p : ℝ))⁻¹ := by
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ 5 ≤ n then (1 : ℝ) / n else 0) := by
    intro n
    split_ifs <;> positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_g
  obtain ⟨n0, hn0⟩ := (ht.eventually_ge_atTop C).exists_forall_of_atTop
  refine ⟨n0, ?_⟩
  have := hn0 (n0 + 1) (by omega)
  refine this.trans (le_of_eq ?_)
  unfold SP
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

lemma small_ratio (ε : ℝ) (hε : 0 < ε) : ∃ P : ℕ,
    (Nat.totient (RP P) : ℝ) ≤ ε * (RP P : ℝ) := by
  obtain ⟨P, hP⟩ := diverge (-Real.log ε)
  refine ⟨P, ?_⟩
  have h1 := totient_le P
  have h2 : Real.exp (-(∑ p ∈ SP P, ((p : ℝ))⁻¹)) ≤ ε := by
    calc Real.exp (-(∑ p ∈ SP P, ((p : ℝ))⁻¹)) ≤ Real.exp (Real.log ε) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = ε := Real.exp_log hε
  have hR : (0 : ℝ) ≤ (RP P : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem main_thm : Filter.Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := small_ratio (ε / 2) (by linarith)
  have hR : (0 : ℝ) < (RP P : ℝ) := by exact_mod_cast RP_pos P
  set B : ℝ := 8 * ((P : ℝ) + 1) + (Nat.totient (RP P) : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * B / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hNN : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N0 ≤ N)
  have hcb := card_bound P N
  have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) :=
    Nat.cast_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hNpos.le)]
  rw [div_lt_iff₀ hNpos]
  -- bound: card ≤ B + φ * N / R, φ/R ≤ ε/2
  have h1 : (Nat.totient (RP P) : ℝ) * ((N : ℝ) / (RP P : ℝ) + 1)
      ≤ (ε / 2) * (N : ℝ) + (Nat.totient (RP P) : ℝ) := by
    have : (Nat.totient (RP P) : ℝ) * ((N : ℝ) / (RP P : ℝ)) ≤ (ε / 2) * (N : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hR]
      nlinarith
    nlinarith
  have h2 : B < ε * (N : ℝ) / 4 := by
    have : 4 * B / ε < (N : ℝ) := lt_of_lt_of_le hN0 hNN
    rw [div_lt_iff₀ hε] at this
    nlinarith
  nlinarith

end OMA.A091529H

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  exact OMA.A091529H.main_thm

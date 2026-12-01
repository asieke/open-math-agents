import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2_H3_R41

/-! Bounds for the product of the odd prime-power contributions to a unitary divisor sum. -/

namespace FreiBound

open OMA.R_Erdos1052_erdos_1052_R2

def term (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

def grid : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => term b * grid k (b + 6)

lemma term_ge_one (q : ℕ) : 1 ≤ term q := by
  simp [term]

lemma term_anti {b q : ℕ} (hb : 0 < b) (hbq : b ≤ q) : term q ≤ term b := by
  have h : (q : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast hb) (by exact_mod_cast hbq)
  unfold term
  linarith

lemma grid_ge_one (k b : ℕ) : 1 ≤ grid k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (term_ge_one b) (ih _)

/-- Successive distinct values congruent to one modulo six are at least six apart. -/
lemma prod_le_grid (k b : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hb : 0 < b) (hr : b % 6 = 1)
    (hq : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, term q) ≤ grid k b := by
  induction k generalizing b Q with
  | zero =>
    have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, grid]
  | succ k ih =>
    by_cases hne : Q.Nonempty
    · let m := Q.min' hne
      have hm : m ∈ Q := Q.min'_mem hne
      have hbm := (hq m hm).1
      have hnext : ∀ q ∈ Q.erase m, b + 6 ≤ q ∧ q % 6 = 1 := by
        intro q hmem
        obtain ⟨hne', hqQ⟩ := Finset.mem_erase.mp hmem
        have hmq : m ≤ q := Q.min'_le _ hqQ
        have hres := (hq q hqQ).2
        exact ⟨by omega, hres⟩
      have hcard : (Q.erase m).card ≤ k := by
        rw [Finset.card_erase_of_mem hm]
        omega
      have htail := ih (b + 6) (Q.erase m) hcard (by omega) (by omega) hnext
      rw [← Finset.mul_prod_erase Q term hm]
      exact mul_le_mul (term_anti hb hbm) htail
        (Finset.prod_nonneg fun q _ => (by linarith [term_ge_one q]))
        (by linarith [term_ge_one b])
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact grid_ge_one _ _

set_option maxRecDepth 8192 in
lemma small_grid : term (2 ^ 5) * grid 9 7 < 2 := by decide +kernel

set_option maxRecDepth 8192 in
lemma large_grid : term (2 ^ 9) * grid 49 7 < 2 := by decide +kernel

lemma residue {n q : ℕ} (hn : ¬ 3 ∣ n) (hq : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have h0 : ¬ 3 ∣ q := fun h => hn (h.trans hq)
  have h2 : ¬ 3 ∣ 1 + q := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (h.trans hs) with h' | h'
    · omega
    · exact hn h'
  omega

lemma even_exp {a : ℕ} (h : 2 ^ a % 3 = 1) : Even a := by
  by_contra ha
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ha
  have hpow : 2 ^ (2 * k) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [pow_succ, Nat.mul_mod, hpow] at h
  omega

lemma card_bound {n : ℕ} (hn : n ≠ 0) (Q : Finset ℕ) (ho : ∀ q ∈ Q, Odd q)
    (hs : (∏ q ∈ Q, (1 + q)) ∣ 2 * n) : Q.card ≤ n.factorization 2 + 1 := by
  have htwo : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    rw [add_comm, ← even_iff_two_dvd]
    exact (ho q hq).add_one
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hn)).mp (htwo.trans hs)
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn, Nat.prime_two.factorization_self,
    add_comm] using hle

lemma term_div {q : ℕ} (hq : 0 < q) : term q = (1 + (q : ℚ)) / q := by
  have hne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [term, add_div, hne, one_div, add_comm]

lemma ratio_eq {n a : ℕ} (hn : 0 < n) (Q : Finset ℕ) (hp : ∀ q ∈ Q, 0 < q)
    (hself : n = 2 ^ a * ∏ q ∈ Q, q)
    (hsum : (1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n) :
    term (2 ^ a) * (∏ q ∈ Q, term q) = 2 := by
  have hden : (n : ℚ) = (2 : ℚ) ^ a * ∏ q ∈ Q, (q : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using
      congrArg (fun x : ℕ => (x : ℚ)) hself
  have hnum : (1 + (2 : ℚ) ^ a) * (∏ q ∈ Q, (1 + (q : ℚ))) = 2 * n := by
    exact_mod_cast hsum
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [term_div (by positivity : 0 < 2 ^ a), Finset.prod_congr rfl (fun q hq => term_div (hp q hq)),
    Finset.prod_div_distrib, div_mul_div_comm]
  push_cast
  rw [hnum, ← hden, mul_div_cancel_right₀ _ hne]

lemma lower_bound {n a : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) (ha5 : 5 ≤ a)
    (he : Even a) (Q : Finset ℕ) (hodd : ∀ q ∈ Q, Odd q ∧ 3 ≤ q)
    (hc : Q.card ≤ a + 1) (hself : n = 2 ^ a * ∏ q ∈ Q, q)
    (hsum : (1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n) : 50 ≤ a := by
  have hq : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    have hd : q ∣ n := by
      rw [hself]
      exact (Finset.dvd_prod_of_mem (fun i : ℕ => i) hq).trans (dvd_mul_left _ _)
    have hs : 1 + q ∣ 2 * n := by
      rw [← hsum]
      exact (Finset.dvd_prod_of_mem (fun i : ℕ => 1 + i) hq).trans (dvd_mul_left _ _)
    have hr := residue h3 hd hs
    obtain ⟨⟨j, hj⟩, hq3⟩ := hodd q hq
    constructor <;> omega
  have hratio := ratio_eq hn Q (fun q hmem => by have := (hq q hmem).1; omega) hself hsum
  have hpos : 0 ≤ ∏ q ∈ Q, term q :=
    Finset.prod_nonneg fun q _ => (by linarith [term_ge_one q])
  by_contra! hsmall
  obtain ⟨k, hk⟩ := he
  -- For exponents from 9 through 48 there are at most 49 odd factors.
  -- For exponents from 5 through 8 there are at most 9.
  by_cases ha9 : 9 ≤ a
  · have hprod := prod_le_grid 49 7 Q (by omega) (by decide) (by decide) hq
    have ht := term_anti (by decide : 0 < 2 ^ 9) (Nat.pow_le_pow_right (by decide : 0 < 2) ha9)
    have h := mul_le_mul ht hprod hpos (by linarith [term_ge_one (2 ^ 9)])
    linarith [large_grid]
  · have hprod := prod_le_grid 9 7 Q (by omega) (by decide) (by decide) hq
    have ht := term_anti (by decide : 0 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) ha5)
    have h := mul_le_mul ht hprod hpos (by linarith [term_ge_one (2 ^ 5)])
    linarith [small_grid]

end FreiBound

open OMA.R_Erdos1052_erdos_1052_R2 FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2_H3_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have ha5 : 5 ≤ a := by
    by_contra! h
    rcases small_two_exponent hn h with h' | h' | h' <;> omega
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg (by omega : a ≠ 0)] at hsum
  have he : Even a := even_exp (residue h3 (hself ▸ dvd_mul_right _ _) (hsum ▸ dvd_mul_right _ _))
  refine ⟨he, lower_bound hn.2 h3 ha5 he Q hodd
    (card_bound hn.2.ne' Q (fun q hq => (hodd q hq).1) (hsum ▸ dvd_mul_left _ _)) hself hsum, ?_⟩
  intro p hp _
  have hd := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').mpr
    (le_refl (n.factorization p))
  have hs := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  exact residue h3 hd
    (hs ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)

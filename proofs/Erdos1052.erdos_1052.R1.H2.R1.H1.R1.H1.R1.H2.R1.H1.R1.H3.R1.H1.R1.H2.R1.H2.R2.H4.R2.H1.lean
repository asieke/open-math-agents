import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R2

/-! The unitary balance excludes all four exponent classes by forcing two distinct
simple prime factors whose successors share an odd prime other than three. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2
-- Credit: @asieke
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     (∃ k ∈ ({277, 317, 331, 353} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →     padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

namespace OMA.FourExponentClasses

lemma exclude {m e k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hk : k ∈ ({277, 317, 331, 353} : Finset ℕ))
    (hm : m % (16 * k) = 8 * k) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨succ_mem, pow_mem, unique_parent, _⟩ := facts hP hK balance
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 8 * k)
    (by simpa only [← Nat.mul_assoc] using hm)
  have seed (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ∉ ({3} : Finset ℕ))
      (hqdiv : q ∣ 2 ^ (8 * k) + 1) : q ∈ P :=
    pow_mem q hq h2 h3 (hqdiv.trans hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have ha := seed 124097 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have hb := seed 257 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 124097 ≠ 257) (unique_parent 43 (by norm_num) (by decide)
      (by decide) _ ha _ hb (by decide) (by decide))
  · have ha := seed 40577 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have hb := succ_mem 6763 (by norm_num) (by decide) (by decide) _ ha (by decide)
    have hc := succ_mem 19 (by norm_num) (by decide) (by decide) _ hb (by decide)
    have hd' := succ_mem 89 (by norm_num) (by decide) (by decide) _ hb (by decide)
    exact (by decide : 19 ≠ 89) (unique_parent 5 (by norm_num) (by decide)
      (by decide) _ hc _ hd' (by decide) (by decide))
  · have ha := seed 275393 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have hb := succ_mem 83 (by norm_num) (by decide) (by decide) _ ha (by decide)
    exact (by decide : 275393 ≠ 83) (unique_parent 7 (by norm_num) (by decide)
      (by decide) _ ha _ hb (by decide) (by decide))
  · have ha := seed 33889 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have hb := succ_mem 3389 (by norm_num) (by decide) (by decide) _ ha (by decide)
    exact (by decide : 33889 ≠ 3389) (unique_parent 5 (by norm_num) (by decide)
      (by decide) _ ha _ hb (by decide) (by decide))

end OMA.FourExponentClasses

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R2.H1 := by
  refine ⟨0, ?_⟩
  rintro n hn hrep ⟨k, hk, hm⟩
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3 ^ 2) ((hrep 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.2.ne'⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hrep p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr hle⟩)
    omega
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact (OMA.FourExponentClasses.exclude hP balance hk hm).elim

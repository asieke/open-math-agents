import OMAReductions.R_oeis_a294730_R1

namespace OMA.R_oeis_a294730_R1

lemma factors_of_prime {a b p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h : a * b = p) :
    a = p ∧ b = 1 := by
  have hap := (Nat.dvd_prime_two_le hp ha).mp ⟨b, h.symm⟩
  subst a
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [Nat.mul_one] using h)⟩

lemma factors_of_twice_prime {a b p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a * b = 2 * p) : (a = 2 ∧ b = p) ∨ (a = p ∧ b = 2) := by
  have even_factor {u v : ℕ} (hv : 2 ≤ v) (heq : u * v = 2 * p) (hd : 2 ∣ u) :
      u = 2 ∧ v = p := by
    obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_assoc] at heq
    have hkv := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
    obtain ⟨hvp, hk⟩ := factors_of_prime hp hv ((Nat.mul_comm v k).trans hkv)
    exact ⟨by simp [hk], hvp⟩
  have hd : 2 ∣ a * b := ⟨p, h⟩
  rcases Nat.prime_two.dvd_mul.mp hd with hda | hdb
  · exact Or.inl (even_factor hb h hda)
  · exact Or.inr (even_factor ha ((Nat.mul_comm b a).trans h) hdb).symm

end OMA.R_oeis_a294730_R1

open OMA.R_oeis_a294730_R1

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hcount
  have hd2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 6) h6
  have hd3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) h6
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hm.ne'⟩
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd3, hm.ne'⟩
  have h3' : 3 ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3⟩
  let s := (m.primeFactors.erase 2).erase 3
  have separate (g : ℕ → ℕ) : m.primeFactors.prod g = g 2 * (g 3 * s.prod g) := by
    dsimp only [s]
    rw [Finset.mul_prod_erase _ g h3', Finset.mul_prod_erase _ g h2]
  let f := fun p => m.factorization p + 1
  have hf2 : 2 ≤ f 2 := Nat.succ_le_succ (Nat.prime_two.factorization_pos_of_dvd hm.ne' hd2)
  have hf3 : 2 ≤ f 3 := Nat.succ_le_succ (Nat.prime_three.factorization_pos_of_dvd hm.ne' hd3)
  have hs : 0 < s.prod f := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have eqn : f 2 * (f 3 * s.prod f) = 2 * n :=
    (separate f).symm.trans ((Nat.card_divisors hm.ne').symm.trans hcount)
  have reconstruct (h : s.prod f = 1) : m = 2 ^ (f 2 - 1) * 3 ^ (f 3 - 1) := by
    have rest : s.prod (fun p => p ^ m.factorization p) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hfp := Finset.prod_eq_one_iff.mp h p hp
      change m.factorization p + 1 = 1 at hfp
      simp [show m.factorization p = 0 by omega]
    have hm' := (Nat.prod_primeFactors_pow_factorization hm.ne').trans
      (separate (fun p => p ^ m.factorization p))
    simpa [rest, f] using hm'
  rcases factors_of_twice_prime hn hf2 (hf3.trans (Nat.le_mul_of_pos_right _ hs)) eqn with
    ⟨ha, hbc⟩ | ⟨ha, hbc⟩
  · obtain ⟨hb, hc⟩ := factors_of_prime hn hf3 hbc
    right
    simpa [ha, hb] using reconstruct hc
  · obtain ⟨hb, hc⟩ := factors_of_prime Nat.prime_two hf3 hbc
    left
    simpa [ha, hb, Nat.mul_comm] using reconstruct hc

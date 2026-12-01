import OMAReductions.R_oeis_a248136_R1

namespace OMA.DelannoyReflection

open OMA.S_oeis_a248136

lemma reflected_choose {p a b k : ℕ} [Fact p.Prime] (hab : a + 1 + b = p) (hk : k < p) :
    ((a + k).choose k : ZMod p) = (-1) ^ k * (b.choose k : ZMod p) := by
  have hsum : ((a + 1 + b : ℕ) : ZMod p) = 0 := by rw [hab, ZMod.natCast_self]
  rw [Nat.cast_add] at hsum
  have href : ((a + 1 : ℕ) : ZMod p) = -(b : ZMod p) := by linear_combination hsum
  have h := ascPochhammer_eval_neg_eq_descPochhammer (ZMod p) (b : ZMod p) k
  rw [← href, ← Nat.cast_ascFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul] at h
  have hf : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    exact Nat.not_le_of_lt hk
  apply mul_left_cancel₀ hf
  linear_combination h

lemma padded_sum {p j : ℕ} (hj : j < p) :
    (D j : ZMod p) = ∑ k ∈ Finset.range p, (j.choose k : ZMod p) * ((j + k).choose k : ZMod p) := by
  simp only [D, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_subset (Finset.range_mono hj)
  intro k _ hk
  have hjk : j < k := by
    simp only [Finset.mem_range] at hk
    omega
  simp [Nat.choose_eq_zero_of_lt hjk]

end OMA.DelannoyReflection

open OMA.DelannoyReflection

theorem OMA.solution : OMA.R_oeis_a248136_R1.H1 := by
  intro p n hp hn hnp
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [padded_sum (p := p) (j := p - n) (by omega),
    padded_sum (p := p) (j := n - 1) (by omega)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp := Finset.mem_range.mp hk
  rw [reflected_choose (a := p - n) (b := n - 1) (by omega) hkp,
    reflected_choose (a := n - 1) (b := p - n) (by omega) hkp]
  ring

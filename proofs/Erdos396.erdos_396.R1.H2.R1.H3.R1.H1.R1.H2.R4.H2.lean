import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4

/-! A finite count of large prime square divisors in the arithmetic progression. -/

open Finset

namespace Erdos396Window

lemma block_count {q T : ℕ} {s : Finset ℕ} (hs : s ⊆ range T)
    (hres : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD q]) : s.card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun x => x / q)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hx)).le))
  · intro x hx y hy hxy
    change x / q = y / q at hxy
    have hrem : x % q = y % q := hres x hx y hy
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
      _ = y % q + q * (y / q) := by rw [hrem, hxy]
      _ = y := Nat.mod_add_div y q

lemma sum_squares_bound (T B n : ℕ) (hB : 0 < B) :
    (∑ j ∈ range n, T / (B + j + 1) ^ 2) + T / (B + n) ≤ T / B := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := B + n
    have hd : 0 < d := by dsimp [d]; omega
    let a := T / (d + 1)
    have hsmall : (a / (d + 1)) * d ≤ a :=
      (Nat.mul_le_mul_left _ (Nat.le_succ d)).trans (Nat.div_mul_le_self _ _)
    have hstep : T / (d + 1) ^ 2 + a ≤ T / d := by
      rw [sq, ← Nat.div_div_eq_div_mul]
      apply (Nat.le_div_iff_mul_le hd).mpr
      change (a / (d + 1) + a) * d ≤ T
      rw [Nat.add_mul]
      calc
        _ ≤ a + a * d := Nat.add_le_add_right hsmall _
        _ = a * (d + 1) := by ring
        _ ≤ T := Nat.div_mul_le_self _ _
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left hstep _).trans ih

end Erdos396Window

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H2 := by
  intro k B M T hB hM hsmooth
  let L := Nat.sqrt (M * T)
  let hit (i j : ℕ) := (range T).filter (fun t =>
    (B + j + 1).Prime ∧ M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
  let window (i : ℕ) := (range L).biUnion (hit i)
  refine ⟨(range (k + 2)).biUnion window, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).1
  · have single (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      apply Erdos396Window.block_count (filter_subset _ _)
      intro x hx y hy
      obtain ⟨hp, hxmod⟩ := (mem_filter.mp hx).2
      have hc : (B + j + 1).Coprime M := hp.coprime_iff_not_dvd.mpr (fun h =>
        (by omega : B < B + j + 1).not_ge (hsmooth _ hp h))
      exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2)
        (hxmod.trans (mem_filter.mp hy).2.2.symm))
    have oneWindow (i : ℕ) : (window i).card ≤ T / B + L + 1 := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => single i j)).trans
      rw [sum_add_distrib]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
      have hsum := (Nat.le_add_right _ _).trans (Erdos396Window.sum_squares_bound T B L (by omega))
      exact (Nat.add_le_add_right hsum L).trans (Nat.le_succ _)
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ => oneWindow i)).trans (by simp [L]))
  · intro t ht hout p hp hpB i hi hdvd
    have hlow : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hupp : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hpL : p ≤ L := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hpos hdvd).trans (by omega))
    let j := p - (B + 1)
    have hj : B + j + 1 = p := by dsimp [j]; omega
    apply hout
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩
    unfold hit
    rw [hj]
    refine mem_filter.mpr ⟨mem_range.mpr ht, hp, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    simpa only [Nat.sub_sub, Nat.add_comm 1 i] using hdvd

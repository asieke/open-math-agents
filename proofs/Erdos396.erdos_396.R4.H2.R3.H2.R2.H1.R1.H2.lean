import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1

/-! A density bound for windows containing a repeated prime factor with too few carries. -/

open Finset

namespace Erdos396SquareTail

lemma floor_step (Y k : ℕ) (hk : 0 < k) :
    Y / (k+1)^2 + Y / (k+1) ≤ Y / k := by
  let j := k+1
  let r := Y/j
  let q := Y/j^2
  have hq : q * j ≤ r := by
    dsimp [q, r]
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have hq' : q * k ≤ r := (Nat.mul_le_mul_left q (by dsimp [j]; omega : k ≤ j)).trans hq
  apply (Nat.le_div_iff_mul_le hk).mpr
  change (q+r)*k ≤ Y
  calc
    (q+r)*k = q*k + r*k := Nat.add_mul ..
    _ ≤ r + r*k := Nat.add_le_add_right hq' _
    _ = r*j := by dsimp [j]; ring
    _ ≤ Y := Nat.div_mul_le_self _ _

/-- Cover the offsets one below positive multiples of squares with bases in (C, C+s].
The extra quotient in the size bound pays for the next square. -/
lemma square_cover (Y C : ℕ) (hC : 0 < C) (s : ℕ) :
    ∃ F : Finset ℕ, F.card + Y/(C+s) ≤ Y/C ∧
      ∀ j, C < j → j ≤ C+s → ∀ m, 0 < m → m ≤ Y → j^2 ∣ m → m-1 ∈ F := by
  induction s with
  | zero =>
    exact ⟨∅, by simp, by intro j hj h; omega⟩
  | succ s ih =>
    obtain ⟨F, hF, cover⟩ := ih
    let j := C+s+1
    let G := (Ioc 0 (Y/j^2)).image (fun t => j^2*t-1)
    have hG : G.card ≤ Y/j^2 := by
      simpa [G] using (card_image_le (s := Ioc 0 (Y/j^2)) (f := fun t => j^2*t-1))
    refine ⟨F ∪ G, ?_, ?_⟩
    · have hstep := floor_step Y (C+s) (by omega)
      change Y/j^2 + Y/j ≤ Y/(C+s) at hstep
      change (F ∪ G).card + Y/j ≤ Y/C
      have hu := card_union_le F G
      omega
    · intro p hp hps m hm hmY hd
      by_cases he : p = j
      · subst p
        obtain ⟨t, rfl⟩ := hd
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨t, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra! hz
          simp [Nat.eq_zero_of_le_zero hz] at hm
        · apply (Nat.le_div_iff_mul_le (by dsimp [j]; positivity)).mpr
          simpa only [Nat.mul_comm t] using hmY
      · exact mem_union_left _ (cover p hp (by dsimp [j] at he; omega) m hm hmY hd)

end Erdos396SquareTail

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1.H2 := by
  classical
  intro N D
  let C := 4*(D*N)+1
  have hC : 0 < C := Nat.succ_pos _
  obtain ⟨M, small⟩ := R_Erdos396_erdos_396_R4_H2_R3_H2_R2.finite_prime_cover
    R_Erdos396_erdos_396_R4_H2_R3_H2_R2.fixed_prime_uniform C C
  refine ⟨max M N, ?_⟩
  intro X hX
  let Y := X+N
  have hN : N ≤ X := (le_max_right M N).trans hX.le
  have hM : M ≤ Y := by
    have := (le_max_left M N).trans hX.le
    dsimp [Y]
    omega
  obtain ⟨E, hE, good⟩ := small Y hM 0
  obtain ⟨F, hF, cover⟩ := Erdos396SquareTail.square_cover Y C hC Y
  let S := E ∪ F
  let shifts := fun i : ℕ => S.image (fun t => t-i)
  let B := (range N).biUnion shifts
  refine ⟨B, ?_, ?_⟩
  · have sizeB : B.card ≤ N*S.card := calc
      B.card ≤ ∑ i ∈ range N, (shifts i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range N, S.card := sum_le_sum (fun i _ => card_image_le)
      _ = _ := by simp
    have sizeF : C*F.card ≤ Y := calc
      _ ≤ C*(Y/C) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hF)
      _ ≤ Y := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have sizeS : C*S.card ≤ 2*Y := calc
      _ ≤ C*(E.card + F.card) := Nat.mul_le_mul_left _ (card_union_le E F)
      _ ≤ _ := by rw [Nat.mul_add]; omega
    have total : 4*(D*(N*S.card)) ≤ 2*Y := calc
      _ = (4*(D*N))*S.card := by ring
      _ ≤ C*S.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := sizeS
    apply (Nat.mul_le_mul_left D sizeB).trans
    dsimp [Y] at total
    omega
  · intro a ha outside i hi p hp high
    have ht : a+i < Y := by dsimp [Y]; omega
    have clear : a+i ∉ S := by
      intro h
      apply outside
      exact mem_biUnion.mpr ⟨i, mem_range.mpr hi,
        mem_image.mpr ⟨a+i, h, Nat.add_sub_cancel _ _⟩⟩
    by_cases hpc : p ≤ C
    · simpa only [Nat.zero_add] using
        good (a+i) ht (fun he => clear (mem_union_left _ he)) p hp hpc
    · have hd : p^2 ∣ a+i+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr high
      have hpow := Nat.le_of_dvd (by omega : 0 < a+i+1) hd
      have hple : p ≤ p^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ hp.pos
      have h := cover p (by omega) (by omega) (a+i+1) (by omega) (by omega) hd
      exact (clear (mem_union_right _ (by simpa using h))).elim

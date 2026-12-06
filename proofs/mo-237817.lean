import OMAStatements.S_mo_237817

namespace MO237817
open OMA.S_mo_237817

lemma shift_pow_apply (R : Type) [CommRing R] (n k : ℕ) (i j : Fin n) :
    (shift R n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have : j.val ≠ i.val + 0 := fun h' => h (Fin.ext (by omega))
      rw [if_neg h, if_neg this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [shift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : i.val + k < n
    · rw [Finset.sum_eq_single ⟨i.val + k, h⟩]
      · simp only [if_true]; split_ifs <;> first | rfl | (exfalso; omega)
      · intro b _ hb
        have : b.val ≠ i.val + k := fun h' => hb (Fin.ext h')
        rw [if_neg this]
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs <;> first | rfl | (exfalso; omega)
      · intro b _
        split_ifs <;> first | rfl | (exfalso; omega)

lemma shift_pow_n (R : Type) [CommRing R] (n : ℕ) : shift R n ^ n = 0 := by
  ext i j
  rw [shift_pow_apply]
  simp only [Matrix.zero_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma shift_pow_ge (R : Type) [CommRing R] (n m : ℕ) (h : n ≤ m) : shift R n ^ m = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, shift_pow_n, mul_zero]

lemma ad_eq (R : Type) [CommRing R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) :
    ad e = ⇑(LinearMap.mulLeft R e - LinearMap.mulRight R e) := by
  funext X
  simp [ad]

lemma iter_eq (R : Type) [CommRing R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (ad e)^[k] = ⇑((LinearMap.mulLeft R e - LinearMap.mulRight R e) ^ k) := by
  rw [ad_eq R, Module.End.coe_pow]

lemma negR_pow (R : Type) [CommRing R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (-LinearMap.mulRight R e : Module.End R (Matrix (Fin n) (Fin n) R)) ^ k
      = (-1) ^ k * LinearMap.mulRight R (e ^ k) := by
  rw [@neg_pow (Module.End R (Matrix (Fin n) (Fin n) R)) _ _ (LinearMap.mulRight R e) k,
    LinearMap.pow_mulRight]

lemma sum_val_eq {n : ℕ} (a : ℕ) (ha : a < n) (f : Fin n → ℚ) :
    (∑ x : Fin n, if x.val = a then f x else 0) = f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ a := fun h' => hb (Fin.ext h')
    rw [if_neg this]
  · simp

lemma part2 (n : ℕ) (hn : 2 ≤ n) : ∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧
    (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  refine ⟨Matrix.of fun i j => if i.val = n - 1 ∧ j.val = 0 then 1 else 0, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [iter_eq ℚ, sub_eq_add_neg,
      ((LinearMap.commute_mulLeft_right (R := ℚ) (shift ℚ n) (shift ℚ n)).neg_right).add_pow]
    rw [Finset.sum_eq_single (n - 1)]
    · intro h
      have := congrFun (congrFun h ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      rw [negR_pow, LinearMap.pow_mulLeft, show 2 * n - 2 - (n - 1) = n - 1 by omega] at this
      rcases neg_one_pow_eq_or (Module.End ℚ (Matrix (Fin n) (Fin n) ℚ)) (n - 1) with hs | hs <;>
        rw [hs] at this <;> simp [Matrix.mul_apply, shift_pow_apply] at this <;>
        rw [sum_val_eq (n - 1) (by omega)] at this <;>
        simp only [sum_val_eq 0 (by omega : 0 < n)] at this <;>
        simp at this <;> exact absurd this (Nat.choose_pos (by omega)).ne'
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rcases le_or_gt n m with h1 | h1
      · rw [LinearMap.pow_mulLeft, shift_pow_ge ℚ n m h1]; simp
      · rw [negR_pow, shift_pow_ge ℚ n (2 * n - 2 - m) (by omega)]; simp
    · intro h; exfalso; rw [Finset.mem_range] at h; omega

lemma part1 (n : ℕ) (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℚ) :
    (ad (shift ℚ n))^[2 * n - 1] X = 0 := by
  rw [iter_eq ℚ, sub_eq_add_neg]
  have h : (LinearMap.mulLeft ℚ (shift ℚ n) + -LinearMap.mulRight ℚ (shift ℚ n)) ^ (2 * n - 1) = 0 := by
    refine Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := n) (n := n)
      (LinearMap.commute_mulLeft_right (R := ℚ) (shift ℚ n) (shift ℚ n)).neg_right ?_ ?_ ?_
    · rw [LinearMap.pow_mulLeft, shift_pow_n]; simp
    · rw [negR_pow, shift_pow_n]; simp
    · omega
  rw [h]; rfl

lemma part3 (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p) (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    (ad (shift (ZMod p) n))^[p] X = 0 := by
  rw [iter_eq (ZMod p), sub_eq_add_neg,
    ((LinearMap.commute_mulLeft_right (R := ZMod p) (shift (ZMod p) n) (shift (ZMod p) n)).neg_right).add_pow]
  have : ∀ m ∈ Finset.range (p + 1), (LinearMap.mulLeft (ZMod p) (shift (ZMod p) n)) ^ m *
      (-LinearMap.mulRight (ZMod p) (shift (ZMod p) n)) ^ (p - m) * ((p.choose m : ℕ) : Module.End (ZMod p) _) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.sub_zero, negR_pow, shift_pow_ge _ n p hnp]
      simp
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with h1 | h1
    · rw [h1, LinearMap.pow_mulLeft, shift_pow_ge _ n p hnp]
      simp
    · have : ((p.choose m : ℕ) : Module.End (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) = 0 := by
        rw [← map_natCast (algebraMap (ZMod p) (Module.End (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)))),
          (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) h1), map_zero]
      rw [this, mul_zero]
  rw [Finset.sum_eq_zero this]; rfl

end MO237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  exact ⟨fun n hn => ⟨fun X _ => MO237817.part1 n hn X, MO237817.part2 n hn⟩,
    fun n p _ hp hnp X _ => MO237817.part3 n p hp hnp X⟩

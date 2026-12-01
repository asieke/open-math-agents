import OMAReductions.R_oeis_a375204_R1

namespace OMA.A375204Powers

lemma evenCoordinates {x y z t : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * t) :
    ∃ u v w : ℤ, x = 2 * u ∧ y = 2 * v ∧ z = 2 * w := by
  have parity (a : ℤ) : a ^ 2 % 4 = a % 2 := by
    rw [sq, Int.mul_emod]
    have lo := Int.emod_nonneg a (by decide : (4 : ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 4)
    interval_cases hv : a % 4 <;> omega
  have := parity x
  have := parity y
  have := parity z
  exact ⟨x / 2, y / 2, z / 2, by omega, by omega, by omega⟩

lemma smallSquare {x : ℤ} (h : x ^ 2 ≤ 3) : x ^ 2 ≤ 1 := by
  have hx : x.natAbs < 2 := (Int.natAbs_lt_iff_sq_lt (b := (2 : ℤ))).mpr (by linarith)
  simpa using (Int.natAbs_le_iff_sq_le (b := (1 : ℤ))).mp (Nat.le_of_lt_succ hx)

lemma firstSquare (k : ℕ) (x y z : ℤ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * ((2 : ℤ) ^ k) ^ 2) :
    x ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
  induction k generalizing x y z with
  | zero =>
    simp only [pow_zero, one_pow, mul_one] at h ⊢
    have hy := smallSquare (x := y) (by linarith [sq_nonneg x, sq_nonneg z])
    have hz := smallSquare (x := z) (by linarith [sq_nonneg x, sq_nonneg y])
    have hx := smallSquare (x := x) (by linarith [sq_nonneg y, sq_nonneg z])
    omega
  | succ k ih =>
    rw [pow_succ (2 : ℤ) k] at h ⊢
    obtain ⟨u, v, w, rfl, rfl, rfl⟩ := @evenCoordinates x y z (3 * ((2 : ℤ) ^ k) ^ 2) (by linear_combination h)
    have hu := ih u v w (by linarith only [h])
    linarith only [hu]

end OMA.A375204Powers

open OMA.S_oeis_a375204 OMA.A375204Powers

theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 := by
  classical
  intro k
  let r : ℕ := 2 ^ k
  have hr : (r : ℤ) = (2 : ℤ) ^ k := by simp [r]
  rw [← hr]
  refine ⟨3 * r ^ 2, ?_, ?_⟩
  · have he : ∃ x : ℕ, ∃ y z : ℤ, ((3 * r ^ 2 : ℕ) : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 :=
      ⟨r, r, r, by push_cast; ring⟩
    rw [a, dif_pos he]
    obtain ⟨y, z, hyz⟩ := Nat.find_spec he
    have hs := firstSquare k (Nat.find he) y z (by
      rw [← hr]
      push_cast at hyz
      linarith only [hyz])
    rw [← hr] at hs
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hs
  · intro j hj
    unfold a
    split
    · rename_i he
      obtain ⟨y, z, hs⟩ := Nat.find_spec he
      have lower (u v : ℤ) (h : (j : ℤ) = (Nat.find he : ℤ)^2 + u^2 + v^2) :
          (Nat.find he : ℤ)^2 ≤ u^2 := by
        apply Int.natAbs_le_iff_sq_le.mp
        simp only [Int.natAbs_natCast]
        exact Nat.find_min' he ⟨(Nat.find he : ℤ), v, by rw [Int.natCast_natAbs, sq_abs]; linarith only [h]⟩
      have hys := lower y z hs
      have hzs := lower z y (by linarith only [hs])
      have hj' : (j : ℤ) < 3 * (r : ℤ) ^ 2 := by exact_mod_cast hj
      have hf : (Nat.find he : ℤ) ^ 2 < (r : ℤ) ^ 2 := by linarith only [hs, hys, hzs, hj']
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hf
    · have hr' : (0 : ℤ) ≤ r := by positivity
      omega

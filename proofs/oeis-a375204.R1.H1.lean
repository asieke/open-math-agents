import OMAReductions.R_oeis_a375204_R1

namespace OMA.A375204Powers

lemma squareResidue (x : ℤ) : ∃ t : ℤ, x ^ 2 = 4 * t + x % 2 := by
  rcases Int.even_or_odd x with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine ⟨u ^ 2, ?_⟩
    have h : (u + u) % 2 = 0 := by omega
    rw [h]
    ring
  · refine ⟨u ^ 2 + u, ?_⟩
    have h : (2 * u + 1) % 2 = 1 := by omega
    rw [h]
    ring

lemma evenCoordinates {x y z t : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * t) :
    ∃ u v w : ℤ, x = 2 * u ∧ y = 2 * v ∧ z = 2 * w := by
  obtain ⟨a, ha⟩ := squareResidue x
  obtain ⟨b, hb⟩ := squareResidue y
  obtain ⟨c, hc⟩ := squareResidue z
  have he : x % 2 + y % 2 + z % 2 = 4 * (t - a - b - c) := by
    linarith only [h, ha, hb, hc]
  refine ⟨x / 2, y / 2, z / 2, ?_, ?_, ?_⟩ <;> omega

lemma smallSquare {x : ℤ} (h : x ^ 2 ≤ 3) : x ^ 2 ≤ 1 := by
  have hb : x.natAbs < (2 : ℤ).natAbs := Int.natAbs_lt_iff_sq_lt.mpr (by linarith)
  have hc : x.natAbs ≤ (1 : ℤ).natAbs := by
    change x.natAbs < 2 at hb
    exact Nat.le_of_lt_succ hb
  simpa using Int.natAbs_le_iff_sq_le.mp hc

lemma firstSquare (k : ℕ) (x y z : ℤ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * ((2 : ℤ) ^ k) ^ 2) :
    x ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
  induction k generalizing x y z with
  | zero =>
    simp only [pow_zero, one_pow, mul_one] at h ⊢
    have hx := smallSquare (x := x) (by linarith [sq_nonneg y, sq_nonneg z])
    have hy := smallSquare (x := y) (by linarith [sq_nonneg x, sq_nonneg z])
    have hz := smallSquare (x := z) (by linarith [sq_nonneg x, sq_nonneg y])
    omega
  | succ k ih =>
    rw [pow_succ (2 : ℤ) k] at h ⊢
    have h' : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (3 * ((2 : ℤ) ^ k) ^ 2) := by
      linear_combination h
    obtain ⟨u, v, w, rfl, rfl, rfl⟩ := evenCoordinates h'
    have hu := ih u v w (by linarith only [h'])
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
      have hy : Nat.find he ≤ y.natAbs := Nat.find_min' he
        ⟨(Nat.find he : ℤ), z, by rw [Int.natCast_natAbs, sq_abs]; linarith only [hs]⟩
      have hz : Nat.find he ≤ z.natAbs := Nat.find_min' he
        ⟨(Nat.find he : ℤ), y, by rw [Int.natCast_natAbs, sq_abs]; linarith only [hs]⟩
      have hys : (Nat.find he : ℤ) ^ 2 ≤ y ^ 2 :=
        Int.natAbs_le_iff_sq_le.mp (by simpa using hy)
      have hzs : (Nat.find he : ℤ) ^ 2 ≤ z ^ 2 :=
        Int.natAbs_le_iff_sq_le.mp (by simpa using hz)
      have hj' : (j : ℤ) < 3 * (r : ℤ) ^ 2 := by exact_mod_cast hj
      have hf : (Nat.find he : ℤ) ^ 2 < (r : ℤ) ^ 2 := by linarith only [hs, hys, hzs, hj']
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hf
    · have hr' : (0 : ℤ) ≤ r := by positivity
      omega

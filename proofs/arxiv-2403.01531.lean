import OMAStatements.S_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  have level_bound {k : ℤ} {x y z h : ℝ} (hp : (x, y, z, h) ∈ starSphere k) :
      (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + h ≤ 1 := by
    have heq : ((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + h) ^ 2 +
        (z - 4 * (k : ℝ) * y) ^ 2 = 1 := hp.2
    nlinarith only [heq, sq_nonneg (z - 4 * (k : ℝ) * y),
      sq_nonneg ((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + h - 1)]
  have horizontal_bounds {k : ℤ} {x y z h : ℝ} (hp : (x, y, z, h) ∈ starSphere k) :
      -1 ≤ x + 2 * (k : ℝ) ∧ x + 2 * (k : ℝ) ≤ 1 := by
    have hh : 0 ≤ h := hp.1
    have hb := level_bound hp
    constructor
    · nlinarith only [hb, hh, sq_nonneg y, sq_nonneg (x + 2 * (k : ℝ) + 1)]
    · nlinarith only [hb, hh, sq_nonneg y, sq_nonneg (x + 2 * (k : ℝ) - 1)]
  constructor
  · intro k hk
    rw [Set.disjoint_left]
    rintro ⟨x, y, z, h⟩ hp0 hpk
    have h0 : -1 ≤ x ∧ x ≤ 1 := by simpa using horizontal_bounds hp0
    obtain ⟨hkl, hku⟩ := horizontal_bounds hpk
    have hk_lower : (-1 : ℤ) ≤ k := by
      exact_mod_cast (show (-1 : ℝ) ≤ (k : ℝ) by linarith only [hkl, h0.2])
    have hk_upper : k ≤ (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) ≤ 1 by linarith only [hku, h0.1])
    have habs : |k| ≤ 1 := abs_le.mpr ⟨hk_lower, hk_upper⟩
    omega
  · apply Set.ext
    rintro ⟨x, y, z, h⟩
    constructor
    · rintro ⟨hp0, hp1⟩
      have h0 : -1 ≤ x ∧ x ≤ 1 := by simpa using horizontal_bounds hp0
      have h1 : x + 2 ≤ 1 := by simpa using (horizontal_bounds hp1).2
      have hx : x = -1 := by linarith only [h0.1, h1]
      have hb : x ^ 2 + y ^ 2 + h ≤ 1 := by simpa using level_bound hp0
      have hh : 0 ≤ h := hp0.1
      have hy_sq : y ^ 2 ≤ 0 := by nlinarith only [hb, hh, hx]
      have hy : y = 0 := by
        by_contra hne
        exact (not_lt_of_ge hy_sq) (sq_pos_of_ne_zero hne)
      have height_zero : h = 0 := by nlinarith only [hb, hh, hx, sq_nonneg y]
      have heq : (x ^ 2 + y ^ 2 + h) ^ 2 + z ^ 2 = 1 := by
        simpa using hp0.2
      have hz : z = 0 := by
        norm_num [hx, hy, height_zero] at heq
        exact heq
      simp [hx, hy, hz, height_zero]
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟩
      constructor <;> norm_num [starSphere]

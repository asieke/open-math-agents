import OMAStatements.S_arxiv_2005_07581

/-- Abel summation bound on `ℕ`: nonincreasing weights `f`, initial sums of `g` bounded by `C`. -/
theorem OMA.abel_bound (f : ℕ → ℝ) (g : ℕ → ℂ) (C : ℝ) (N : ℕ)
    (hf : 0 ≤ f N)
    (hmono : ∀ k, k < N → f (k + 1) ≤ f k)
    (hB : ∀ n, n ≤ N → ‖∑ k ∈ Finset.range (n + 1), g k‖ ≤ C) :
    ‖∑ k ∈ Finset.range (N + 1), (f k : ℂ) * g k‖ ≤ C * f 0 := by
  have h1 : ∑ k ∈ Finset.range (N + 1), (f k : ℂ) * g k
      = ∑ k ∈ Finset.range (N + 1), f k • g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul]
  rw [h1, Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  calc ‖f N • ∑ i ∈ Finset.range (N + 1), g i
          - ∑ i ∈ Finset.range N, (f (i + 1) - f i) • ∑ j ∈ Finset.range (i + 1), g j‖
      ≤ ‖f N • ∑ i ∈ Finset.range (N + 1), g i‖
          + ‖∑ i ∈ Finset.range N, (f (i + 1) - f i) • ∑ j ∈ Finset.range (i + 1), g j‖ :=
        norm_sub_le _ _
    _ ≤ f N * C + ∑ i ∈ Finset.range N, (f i - f (i + 1)) * C := by
        apply add_le_add
        · rw [norm_smul, Real.norm_of_nonneg hf]
          exact mul_le_mul_of_nonneg_left (hB N le_rfl) hf
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          have hm := hmono i hi'
          rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
          exact mul_le_mul_of_nonneg_left (hB i hi'.le) (by linarith)
    _ = C * f 0 := by
        rw [← Finset.sum_mul, Finset.sum_range_sub']
        ring

/-- Reindex a sum over an integer interval starting at `m` by `i ↦ m + i`. -/
theorem OMA.sum_Icc_up (F : ℤ → ℂ) (m : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.Icc m (m + N), F k = ∑ i ∈ Finset.range (N + 1), F (m + i) := by
  have h : Finset.Icc m (m + N) = (Finset.range (N + 1)).image (fun i : ℕ => m + (i : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(k - m).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h, Finset.sum_image]
  intro x _ y _ hxy
  simpa using hxy

/-- Reindex a sum over an integer interval ending at `n` by `i ↦ n - i`. -/
theorem OMA.sum_Icc_down (F : ℤ → ℂ) (n : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (n - N) n, F k = ∑ i ∈ Finset.range (N + 1), F (n - i) := by
  have h : Finset.Icc (n - N) n = (Finset.range (N + 1)).image (fun i : ℕ => n - (i : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(n - k).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h, Finset.sum_image]
  intro x _ y _ hxy
  simpa using hxy

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hb
  constructor
  · intro hmono K1 K2 h1 h12 h2
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, K2 = K1 + N := ⟨(K2 - K1).toNat, by omega⟩
    rw [OMA.sum_Icc_up]
    have key := OMA.abel_bound (fun i => a (K1 + i)) (fun i => b (K1 + i)) C N
      (ha _ (by omega) (by omega)) ?_ ?_
    · simpa using key
    · intro k hk
      have := hmono (K1 + k) (by omega) (by omega)
      simpa [add_assoc] using this
    · intro n hn
      rw [← OMA.sum_Icc_up]
      exact hb _ _ (by omega) (by omega) (by omega)
  · intro hmono K1 K2 h1 h12 h2
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, K1 = K2 - N := ⟨(K2 - K1).toNat, by omega⟩
    rw [OMA.sum_Icc_down]
    have key := OMA.abel_bound (fun i => a (K2 - i)) (fun i => b (K2 - i)) C N
      (ha _ (by omega) (by omega)) ?_ ?_
    · simpa using key
    · intro k hk
      have := hmono (K2 - (k + 1 : ℕ)) (by omega) (by omega)
      have e : K2 - ((k + 1 : ℕ) : ℤ) + 1 = K2 - (k : ℤ) := by push_cast; ring
      rw [e] at this
      exact this
    · intro n hn
      rw [← OMA.sum_Icc_down]
      exact hb _ _ (by omega) (by omega) (by omega)

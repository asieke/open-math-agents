import OMAStatements.S_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  simp only
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hlo : b₄ - b₁ < (a - c) * x := by nlinarith
    have hhi : (a - c) * x < b₃ - b₂ := by nlinarith
    have hrange : min ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) < (x : ℝ) ∧
        (x : ℝ) < max ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hn | hp
      · have e1 : (x : ℝ) < (b₄ - b₁) / (a - c) := by
          rw [lt_div_iff_of_neg hn]; linarith
        have e2 : (b₃ - b₂) / (a - c) < x := by
          rw [div_lt_iff_of_neg hn]; linarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) e2, lt_of_lt_of_le e1 (le_max_left _ _)⟩
      · have e1 : (b₄ - b₁) / (a - c) < x := by
          rw [div_lt_iff₀ hp]; linarith
        have e2 : (x : ℝ) < (b₃ - b₂) / (a - c) := by
          rw [lt_div_iff₀ hp]; linarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) e1, lt_of_lt_of_le e2 (le_max_right _ _)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have := Int.floor_lt.mpr hrange.1
        omega
      · have := Int.lt_ceil.mpr hrange.2
        omega
    · have hm : max (a * x + b₂) (c * x + b₄) < (y : ℝ) := max_lt h2 h4
      have hf : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.mpr hm
      have hf' : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y := hf
      have hf'' : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ y := by exact_mod_cast hf'
      exact lt_of_le_of_lt hf'' (lt_min h1 h3)
  · rintro ⟨x, -, hx⟩
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_⟩
    have hl := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    have hm1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hm2 := lt_of_lt_of_le hx (min_le_right _ _)
    have hM1 := le_max_left (a * x + b₂) (c * x + b₄)
    have hM2 := le_max_right (a * x + b₂) (c * x + b₄)
    push_cast at hm1 hm2 ⊢
    refine ⟨hm1, by linarith, hm2, by linarith⟩

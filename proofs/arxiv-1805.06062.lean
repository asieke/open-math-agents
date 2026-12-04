import OMAStatements.S_arxiv_1805_06062

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have hd₁ne : d₁ ≠ 0 := ne_of_gt hd₁
  have hqDiv : 0 ≤ q / d₁ := div_nonneg hq.le hd₁.le
  have hd₂Div : 0 ≤ d₂ / d₁ := div_nonneg hd₂.le hd₁.le
  have hexpand : n₂ * q - d₂ * p =
      (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp [hd₁ne]
    ring
  have hbound : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [hexpand]
    simpa only [abs_mul, abs_of_nonneg hqDiv, abs_of_nonneg hd₂Div] using
      (abs_add_le ((q / d₁) * (n₂ * d₁ - n₁ * d₂)) ((d₂ / d₁) * (n₁ * q - d₁ * p)))
  refine ⟨hbound, ?_⟩
  intro hdet hfirst hqle
  have hqDivLe : q / d₁ ≤ 1 := (div_le_iff₀ hd₁).2 (by simpa only [one_mul] using hqle)
  calc
    |n₂ * q - d₂ * p| ≤ q / d₁ + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
      simpa only [hdet, mul_one] using hbound
    _ ≤ 1 + (d₂ / d₁) * d₁ := add_le_add hqDivLe (mul_le_mul_of_nonneg_left hfirst hd₂Div)
    _ = 1 + d₂ := by rw [div_mul_cancel₀ d₂ hd₁ne]

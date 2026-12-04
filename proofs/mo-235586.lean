import OMAStatements.S_mo_235586

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1 0 ⟨1, by simp⟩
    refine ⟨k, ?_⟩
    calc
      a = (a * 1 + b) - (a * 0 + b) := by ring
      _ = (k : ℝ) := hk
  · rintro ⟨k, hk⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    calc
      (a * x + b) - (a * y + b) = a * (x - y) := by ring
      _ = (k : ℝ) * (n : ℝ) := by rw [hk, hn]
      _ = ((k * n : ℤ) : ℝ) := (Int.cast_mul k n).symm

import OMAStatements.S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha₁
  have root_iff (x : ℝ) : a₁ * x + a₀ = 0 ↔ x = -a₀ / a₁ := by
    rw [eq_div_iff ha₁, mul_comm x a₁]
    constructor <;> intro h <;> linarith
  have bound_iff : |-a₀ / a₁| < r ↔ |a₀| < r * |a₁| := by
    rw [abs_div, abs_neg, div_lt_iff₀ (abs_pos.mpr ha₁)]
  constructor
  · rintro ⟨x, hx, hroot⟩
    rw [(root_iff x).mp hroot] at hx
    exact bound_iff.mp hx
  · intro h
    exact ⟨-a₀ / a₁, bound_iff.mpr h, (root_iff _).mpr rfl⟩

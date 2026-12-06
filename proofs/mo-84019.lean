import OMAStatements.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  show y = Real.arcosh x ↔ 0 ≤ y ∧ Real.cosh y = x
  constructor
  · rintro rfl
    exact ⟨Real.arcosh_nonneg hx, Real.cosh_arcosh hx⟩
  · rintro ⟨hy, rfl⟩
    exact (Real.arcosh_cosh hy).symm

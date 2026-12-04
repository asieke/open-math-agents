import OMAStatements.S_mo_362150

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have h₁ : {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
    ext x
    change |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1
    exact abs_le
  have h₂ : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    ext x
    change |2 * x| ≤ 1 ↔ -(1 / 2) ≤ x ∧ x ≤ 1 / 2
    rw [abs_le]
    constructor <;> intro ⟨hl, hu⟩ <;> constructor <;> linarith
  constructor
  · rw [h₁, Real.volume_Icc]
    norm_num
  · rw [h₂, Real.volume_Icc]
    norm_num

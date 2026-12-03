import OMAStatements.S_mo_380342

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have layer :
      {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} =
        Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    change ((0 < x ∧ x < L) ∧ min |x| |x - L| < r) ↔
      (0 < x ∧ x < r) ∨ (L - r < x ∧ x < L)
    constructor
    · rintro ⟨⟨hx0, hxL⟩, hx⟩
      rw [abs_of_pos hx0, abs_of_neg (sub_neg.mpr hxL), min_lt_iff] at hx
      rcases hx with hxr | hrx
      · exact Or.inl ⟨hx0, hxr⟩
      · exact Or.inr ⟨by linarith, hxL⟩
    · intro hx
      have bounds : 0 < x ∧ x < L := by
        rcases hx with ⟨hx0, hxr⟩ | ⟨hrx, hxL⟩
        · exact ⟨hx0, by linarith⟩
        · exact ⟨by linarith, hxL⟩
      refine ⟨bounds, ?_⟩
      rw [abs_of_pos bounds.1, abs_of_neg (sub_neg.mpr bounds.2), min_lt_iff]
      rcases hx with ⟨_, hxr⟩ | ⟨hrx, _⟩
      · exact Or.inl hxr
      · exact Or.inr (by linarith)
  have disjoint : Disjoint (Set.Ioo 0 r) (Set.Ioo (L - r) L) := by
    apply Set.disjoint_left.mpr
    intro x hx_left hx_right
    have hxr := hx_left.2
    have hrx := hx_right.1
    linarith
  rw [layer, measure_union disjoint measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    sub_zero, sub_sub_cancel, ← ENNReal.ofReal_add hr hr, two_mul]

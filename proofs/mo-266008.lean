import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  have hden : ∀ p ∈ S, 1 - f p ≤ 1 - f p / p := by
    intro p hp
    have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.one_le
    exact sub_le_sub_left (div_le_self (hS p hp).2.1 hp_one) 1
  refine (Finset.prod_le_prod ?_ ?_).trans hY
  · intro p hp
    exact inv_nonneg.mpr ((sub_nonneg.mpr (hS p hp).2.2.le).trans (hden p hp))
  · intro p hp
    exact inv_anti₀ (sub_pos.mpr (hS p hp).2.2) (hden p hp)

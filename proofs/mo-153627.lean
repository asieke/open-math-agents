import OMAStatements.S_mo_153627

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  let q : Poly (Option α) := p.map some - Poly.proj none
  have hq (v : Option α → ℕ) : p (v ∘ some) = (v none : ℤ) ↔ q v = 0 := by
    simp only [q, Poly.sub_apply, Poly.map_apply, Poly.proj_apply, sub_eq_zero]
  exact ⟨q, hq, Dioph.of_no_dummies _ q hq⟩

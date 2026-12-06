import OMAStatements.S_mo_291727

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ hR hprod hlim x c
  have hc : ∀ p, c p = (Zp p 2)⁻¹ := by
    intro p
    have := h1 p
    simp only [c, x]
    field_simp
  have hcprod : HasProd c (Z 2)⁻¹ := by
    have : c = fun p => (Zp p 2)⁻¹ := funext hc
    rw [this]
    unfold HasProd at hprod ⊢
    have h := hprod.inv₀ hZ
    refine h.congr ?_
    intro s
    simp [Finset.prod_inv_distrib]
  have ht : ∏' p, c p = (Z 2)⁻¹ := hcprod.tprod_eq
  refine ⟨hcprod, ?_, ?_, ?_⟩
  · rw [ht]; rw [div_eq_mul_inv]
  · rw [ht]
    have := hlim.div_const (Z 2)
    simpa [mul_div_assoc, div_eq_mul_inv, mul_assoc] using this
  · intro p
    have hx : x p ≠ 0 := div_ne_zero (h1 p) (h2 p)
    have hp := h1 p
    constructor
    · intro h
      have : (Zp p 1)⁻¹ * x p = 1 * x p := by rw [one_mul]; exact h
      have := mul_right_cancel₀ hx this
      simpa using this
    · intro h
      simp [c, h]

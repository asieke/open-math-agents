import OMAStatements.S_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    apply (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℂ) ≠ 0)).mp
    simpa only [MonoidAlgebra.single_mul_single, mul_one] using
      h (MonoidAlgebra.single x (1 : ℂ)) (MonoidAlgebra.single y (1 : ℂ))
  · intro h a b
    let : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm a b

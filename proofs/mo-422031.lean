import OMAStatements.S_mo_422031

open OMA.S_mo_422031 in
theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro h
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) | ∀ s ∈ Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have t1 : t = 1 := Subsingleton.elim _ _
    subst t1
    have : s = 1 := by
      ext i j
      rw [ht]
      fin_cases i <;> fin_cases j <;> simp [diag]
    simp [this]
  rw [← h] at hg
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({(0 : K), 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have := congrFun (congrFun (hg (Units.mk0 x hx0)) 0) 1
  simp [g, diag, Matrix.mul_apply, Fin.sum_univ_two] at this
  have h2 : x * x = 1 := by
    calc x * x = x * x⁻¹ := by rw [this]
      _ = 1 := mul_inv_cancel₀ hx0
  have h3 : (x + 1) * (x + 1) = 0 := by
    have : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination h2 + (x + 1) * this
  have := mul_self_eq_zero.mp h3
  apply hx1
  linear_combination this - CharTwo.two_eq_zero (R := K)

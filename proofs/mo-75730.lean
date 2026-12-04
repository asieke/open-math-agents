import OMAStatements.S_mo_75730

open Matrix OMA.S_mo_75730

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro h
  let e : Fin 2 → ℝ := ![1, 0]
  have he : e ≠ 0 := by
    intro hzero
    simpa [e] using congrFun hzero (0 : Fin 2)
  have hzero (c : Fin 2 → ℝ) : ellipsoid 0 c = Set.univ := by
    ext x
    simp [ellipsoid, quadratic]
  have hinterior (c : Fin 2 → ℝ) : (interior (ellipsoid 0 c)).Nonempty := by
    rw [hzero, interior_univ]
    exact ⟨0, Set.mem_univ _⟩
  have hmem (x : Fin 2 → ℝ) : x ∈ ellipsoid 0 0 ∩ ellipsoid 0 e := by
    simp [hzero]
  obtain ⟨A, z, hA, hsub, _⟩ :=
    h 0 0 0 e PosSemidef.zero PosSemidef.zero he.symm (hinterior 0) (hinterior e) ⟨0, hmem 0⟩
  have hq : 0 < quadratic A e := by
    simpa only [quadratic, star_trivial] using hA.dotProduct_mulVec_pos he
  let t : ℝ := 1 + (quadratic A e)⁻¹
  have ht : 1 ≤ t := le_add_of_nonneg_right (inv_nonneg.mpr hq.le)
  have htq : 1 < t * quadratic A e := by
    dsimp only [t]
    rw [add_mul, one_mul, inv_mul_cancel₀ hq.ne']
    linarith
  have hx := hsub (hmem (z + t • e))
  change quadratic A ((z + t • e) - z) ≤ 1 at hx
  rw [add_sub_cancel_left] at hx
  simp only [quadratic, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hx
  change t * (t * quadratic A e) ≤ 1 at hx
  exact (htq.trans_le (le_mul_of_one_le_left (zero_le_one.trans htq.le) ht)).not_ge hx

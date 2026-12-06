import OMAStatements.S_mo_127106

open OMA.S_mo_127106

theorem OMA.mo127106_mem_aux {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (w y : G)
    (hw : w ∈ N) : w * (y * w⁻¹ * y⁻¹) ∈ N :=
  N.mul_mem hw (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hw) y)

theorem OMA.mo127106_not_conj_aux {G : Type*} [Group G] (f : G →* Multiplicative ℤ) (a b : G)
    (ha : f a = 1) (hb : f b ≠ 1) : ¬ IsConj a b := by
  intro h
  have h2 := f.map_isConj h
  rw [isConj_iff_eq, ha] at h2
  exact hb h2.symm

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  have hc : c = w * (y * w⁻¹ * y⁻¹) := by
    have h : y ^ 2013 * y = y * y ^ 2013 := ((Commute.refl y).pow_left 2013).eq
    simp only [w, c, mul_inv_rev, mul_assoc]
    rw [← mul_assoc (y ^ 2013) y, h, mul_assoc y, mul_inv_cancel_left]
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
  have hφx : φ x = Multiplicative.ofAdd 1 := by simp [φ, x]
  have hφy : φ y = 1 := by simp [φ, y]
  have hφc : φ c = 1 := by
    rw [c, map_mul, map_mul, map_mul, map_inv, map_inv, hφx, hφy]
    simp
  have hφw : φ w = Multiplicative.ofAdd 1 := by
    rw [w, map_mul, map_pow, hφx, hφy, one_pow, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]
    have hw : w ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
      Subgroup.subset_normalClosure (Set.mem_singleton w)
    have := OMA.mo127106_mem_aux (Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2)))) w y hw
    revert this
    generalize w = W
    exact id
  · intro h
    let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
    have := congrArg ψ h
    simp [ψ, c, x, y] at this
    revert this
    decide
  · refine OMA.mo127106_not_conj_aux φ c w hφc ?_
    rw [hφw]
    decide
  · refine OMA.mo127106_not_conj_aux φ c w⁻¹ hφc ?_
    rw [map_inv, hφw]
    decide

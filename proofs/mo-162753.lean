import OMAStatements.S_mo_162753

open OMA.S_mo_162753

theorem OMA.hTest_good : FlatUnitVolumeTangent
    (fun i j p => if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hc : i = 0 ∧ j = 0
    · simp only [hc, and_self, if_true]
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
    · simp only [hc, if_false]
      exact contDiff_const
  · intro i j x y
    by_cases hc : i = 0 ∧ j = 0
    · simp only [hc, and_self, if_true]
      refine ⟨trivial, ?_⟩
      have : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
    · simp [hc]
  · intro i j p
    simp only [and_comm]
  · intro j x y
    simp
  · simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro hm
  have h := (hm _ OMA.hTest_good).2.2.1 1 0 (0, 1/4)
  simp [starFirst] at h
  have : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    have : 2 * Real.pi * 4⁻¹ = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [this] at h
  norm_num at h

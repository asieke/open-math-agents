import OMAStatements.S_mo_334850

theorem val_eq_aux (B : ℤ) (a : ℕ) (h : B % 2 ^ (a + 1) = 2 ^ a) :
    padicValInt 2 B = a := by
  have hpos : (0:ℤ) < 2 ^ a := by positivity
  have hB : B ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have h1 : (2 : ℤ) ^ a ∣ B := by
    have := Int.emod_add_mul_ediv B (2 ^ (a + 1))
    rw [h, pow_succ] at this
    exact ⟨1 + 2 * (B / (2 ^ a * 2)), by linear_combination -this⟩
  have h2 : ¬ (2 : ℤ) ^ (a + 1) ∣ B := by
    intro hd
    have := Int.emod_eq_zero_of_dvd hd
    omega
  have e1 := (padicValInt_dvd_iff (p := 2) a B).1 h1
  have e2 := (padicValInt_dvd_iff (p := 2) (a+1) B)
  rcases e1 with e1 | e1
  · exact absurd e1 hB
  · by_contra hne
    apply h2
    have : ((2:ℕ):ℤ) ^ (a + 1) ∣ B := e2.2 (Or.inr (by omega))
    simpa using this

theorem v1 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 1 + 14)) = 7 := by
  apply val_eq_aux
  decide +kernel

theorem v2 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 2 + 14)) = 5 := by
  apply val_eq_aux
  decide +kernel

theorem v3 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 3 + 14)) = 6 := by
  apply val_eq_aux
  decide +kernel

theorem v4 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 4 + 14)) = 5 := by
  apply val_eq_aux
  decide +kernel

theorem v5 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 5 + 14)) = 8 := by
  apply val_eq_aux
  decide +kernel

theorem v6 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 6 + 14)) = 5 := by
  apply val_eq_aux
  decide +kernel

theorem v7 : padicValInt 2 (OMA.S_mo_334850.Bpm (24 * 7 + 14)) = 6 := by
  apply val_eq_aux
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · decide +kernel
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · rw [v1, v2]; omega
      · rw [v1, v3]; omega
    · decide +kernel
  · refine ⟨5, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 := by omega
      rw [v5]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [v1]; omega
      · rw [v2]; omega
      · rw [v3]; omega
      · rw [v4]; omega
      · rw [v6]; omega
      · rw [v7]; omega
    · decide +kernel

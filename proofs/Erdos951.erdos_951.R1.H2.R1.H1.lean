import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1

/-! An integer prime matching bounds the number of Beurling indices below a real cutoff. -/

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro h a ha
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h a ha)
  refine Filter.eventually_atTop.2 ⟨(N : ℝ), ?_⟩
  intro x hx
  obtain ⟨f, hf, hinj⟩ := hN ⌊x⌋₊ (Nat.le_floor hx)
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < (⌊x⌋₊ : ℝ) + 1} :=
    fun _ hi => lt_of_le_of_lt hi (Nat.lt_floor_add_one x)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn f (fun i hi => hf i (hsub hi))
    (hinj.mono hsub) (Nat.primesLE ⌊x⌋₊).finite_toSet

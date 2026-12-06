import OMAStatements.S_mo_88475

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx hx0 T hT
  have hn : Continuous fun t => ‖x t‖ := continuous_norm.comp hx
  obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_isMaxOn
    ⟨0, ⟨le_refl _, hT⟩⟩ hn.continuousOn
  have hle : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ ‖x t0‖ := fun t ht => hmax ht
  have h2 : ∀ r : ℝ, (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ r) ↔ ‖x t0‖ ≤ r := by
    intro r
    exact ⟨fun h => h t0 ht0, fun h t ht => (hle t ht).trans h⟩
  refine ⟨‖x t0‖, ⟨t0, ht0, rfl⟩, h2, ?_⟩
  intro R hR
  constructor
  · intro hRM
    set S : Set ℝ := Set.Icc 0 T ∩ {t | R ≤ ‖x t‖} with hS
    have hSc : IsCompact S :=
      (isCompact_Icc).inter_right (isClosed_le continuous_const hn)
    have hSne : S.Nonempty := ⟨t0, ht0, hRM⟩
    have hmem : sInf S ∈ S := hSc.sInf_mem hSne
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    obtain ⟨⟨hτ0, hτT⟩, hτR⟩ := hmem
    have hτpos : 0 ≤ sInf S := hτ0
    obtain ⟨c, hc, hcR⟩ : ∃ c ∈ Set.Icc 0 (sInf S), ‖x c‖ = R := by
      have := intermediate_value_Icc hτpos hn.continuousOn
      have hmem' : R ∈ Set.Icc (‖x 0‖) (‖x (sInf S)‖) := by
        rw [hx0, norm_zero]; exact ⟨hR.le, hτR⟩
      exact this hmem'
    have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans hτT⟩, hcR.ge⟩
    have hc' : sInf S ≤ c := csInf_le hbdd hcS
    have hceq : c = sInf S := le_antisymm hc.2 hc'
    refine ⟨sInf S, ⟨hτ0, hτT⟩, hceq ▸ hcR, ?_⟩
    intro s hs0 hsτ
    by_contra hcon
    rw [not_lt] at hcon
    have hsS : s ∈ S := ⟨⟨hs0, hsτ.le.trans hτT⟩, hcon⟩
    exact absurd (csInf_le hbdd hsS) (not_le.mpr hsτ)
  · rintro ⟨τ, hτ, hτR, -⟩
    exact hτR ▸ hle τ hτ

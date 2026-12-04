import OMAStatements.S_mo_124337

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  let axes : Finset (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)}
  have axes_card : axes.card = 2 := by decide +kernel
  constructor
  · intro S hS
    by_cases hzero : (0, 0) ∈ S
    · have hsub : S ⊆ ({(0, 0)} : Finset (ZMod 2 × ZMod 2)) := by
        intro u hu
        apply Finset.mem_singleton.mpr
        by_contra hne
        have hp := hS.2 u hu (0, 0) hzero hne
        simp at hp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have nonzero_null : ∀ u : ZMod 2 × ZMod 2,
          u.1 * u.2 = 0 → u ≠ (0, 0) → u = (1, 0) ∨ u = (0, 1) := by
        decide +kernel
      have hsub : S ⊆ axes := by
        intro u hu
        have hne : u ≠ (0, 0) := fun h => hzero (h ▸ hu)
        rcases nonzero_null u (hS.1 u hu) hne with rfl | rfl <;> simp [axes]
      exact (Finset.card_le_card hsub).trans axes_card.le
  · refine ⟨axes, ?_, axes_card⟩
    simp only [axes, OMA.S_mo_124337.good, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro u (rfl | rfl) <;> simp
    · rintro u (rfl | rfl) v (rfl | rfl) huv <;> simp_all

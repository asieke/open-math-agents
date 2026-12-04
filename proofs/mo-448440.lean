import OMAStatements.S_mo_448440

open OMA.S_mo_448440

theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hBound H hH r hr
  have hFirst : IsProperRetract H (⊤ : Subgroup G) :=
    ⟨hH, r.comp (⊤ : Subgroup G).subtype, fun x => hr x⟩
  have extend (k : ℕ) (hk : k ∈ retractChainLengths H) :
      k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    obtain ⟨hPositive, L, hStart, hStep⟩ := hk
    let M : ℕ → Subgroup G := fun
      | 0 => ⊤
      | i + 1 => L i
    refine ⟨by omega, M, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change IsProperRetract (L 0) (⊤ : Subgroup G)
      rw [hStart]
      exact hFirst
    | succ i =>
      change IsProperRetract (L (i + 1)) (L i)
      exact hStep i (by omega)
  have hBoundH : BddAbove (retractChainLengths H) := by
    refine ⟨retractChainLength (⊤ : Subgroup G), ?_⟩
    intro k hk
    exact (Nat.le_succ k).trans (le_csSup hBound (extend k hk))
  have hNonempty : (retractChainLengths H).Nonempty := by
    refine ⟨1, le_rfl, fun _ => H, rfl, ?_⟩
    intro i hi
    omega
  have hMax : retractChainLength H ∈ retractChainLengths H :=
    Nat.sSup_mem hNonempty hBoundH
  change retractChainLength H + 1 ≤ sSup (retractChainLengths (⊤ : Subgroup G))
  exact le_csSup hBound (extend _ hMax)

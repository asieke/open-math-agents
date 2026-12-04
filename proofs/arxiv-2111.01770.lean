import OMAStatements.S_arxiv_2111_01770

open OMA.S_arxiv_2111_01770

theorem OMA.towerDifferential_of_even {j : ℕ} (hj : Even j) (x : ZMod 2) :
    towerDifferential j x = (0, x) := by
  have hodd : Odd (j + 1) := by
    obtain ⟨k, hk⟩ := hj
    exact ⟨k, by omega⟩
  have hsub : 2 * j + 1 - j = j + 1 := by omega
  have hle : j ≤ 2 * j + 1 := by omega
  simp [towerDifferential, hj, rightSquare, hle, hsub, hodd,
    Nat.choose_succ_self_right, hodd.natCast_zmod_two]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  constructor
  · intro j
    have hsub : 2 * j + 1 - 1 = 2 * j := by omega
    have hnodd : ¬ Odd (2 * j) := Nat.not_odd_iff_even.mpr ⟨j, by omega⟩
    simp [rightSquare, hsub, hnodd]
  · intro j _
    constructor
    · intro c hc
      refine ⟨fun _ => rfl, ?_⟩
      by_cases hj : Even j
      · rw [OMA.towerDifferential_of_even hj, hc hj]
        rfl
      · simp [towerDifferential, hj]
    · intro z hz hcycle
      refine ⟨z.1, ⟨?_, ?_⟩, ?_⟩
      · intro hj
        rw [OMA.towerDifferential_of_even hj] at hcycle
        exact congrArg Prod.snd hcycle
      · by_cases hj : Even j
        · refine ⟨z.2, ?_⟩
          simp [OMA.towerDifferential_of_even hj]
        · refine ⟨0, ?_⟩
          simp [towerDifferential, hj, Prod.ext_iff, hz hj]
      · intro c hc
        obtain ⟨x, hx⟩ := hc.2
        simpa [towerDifferential] using (congrArg Prod.fst hx).symm

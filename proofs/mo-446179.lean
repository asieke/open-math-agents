import OMAStatements.S_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hq : q = 0 := by
        simpa using congrArg Prod.fst (h 1 0 0 1)
      have hs : s = p + s := by
        simpa using congrArg Prod.snd (h 1 0 0 1)
      exact ⟨by linarith, hq⟩
    · rintro ⟨rfl, rfl⟩ a b c d
      apply Prod.ext <;> dsimp <;> ring
  · intro a b
    constructor
    · intro h
      exact ⟨by simpa using h 0 1, by simpa using h 1 0⟩
    · rintro ⟨rfl, rfl⟩ c d
      simp
  · intro a b
    apply Prod.ext
    · rfl
    · change r * a + s * b = s * b - (-r) * a
      ring

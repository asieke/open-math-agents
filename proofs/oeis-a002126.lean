import OMAStatements.S_oeis_a002126

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main := by
  refine ⟨fun n => ((Finset.range (n + 1)).filter fun p =>
      (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card, fun n => ?_, fun b hb => ?_⟩
  · -- the witness is the counting formula itself (the two filters agree up to
    -- the choice of decidability instance)
    congr
  · -- any other sequence satisfying the defining equation agrees pointwise
    funext n
    rw [hb n]

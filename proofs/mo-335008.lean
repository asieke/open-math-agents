import OMAStatements.S_mo_335008

namespace OMA.S_mo_335008

-- The diagram on `ω + ω` whose stages are `{false}` on the first copy of `ω`
-- and `{false, true}` on the second copy.
def jumpDiagram : Diagram where
  stage := fun i => {b | b = false ∨ (ofLex i).1 = 1}
  pointed := fun _ => Or.inl rfl
  inclusion := by
    intro i j hij b hb
    rcases hb with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have h1 : (ofLex i).1 ≤ (ofLex j).1 := by
        rcases Prod.Lex.le_iff.1 hij with h' | h'
        · exact le_of_lt h'
        · exact le_of_eq h'.1
      rw [h] at h1
      exact le_antisymm (Fin.le_last _) h1
  factorsAtSuccessor := fun _ _ hb => hb

-- The Boolean value of a vertex is invariant along transitions.
def jumpValue : Quot (Transition jumpDiagram) → Bool :=
  Quot.lift (fun v => v.2.val) (fun _ _ h => h.2)

end OMA.S_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨OMA.S_mo_335008.jumpDiagram, fun hsurj => ?_⟩
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex (1, 0), ⟨true, Or.inr rfl⟩⟩)
  have hval : x.val = true := congrArg OMA.S_mo_335008.jumpValue hx
  rcases x.property with h | h
  · rw [hval] at h
    exact Bool.noConfusion h
  · exact absurd h (by decide)

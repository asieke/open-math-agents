import OMAStatements.S_mo_201838

open CategoryTheory CategoryTheory.Limits

theorem OMA.noPath_C_P : ∀ p : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.P, False := by
  intro p
  cases p with
  | cons q e =>
    obtain ⟨e⟩ := e
    rcases e with ⟨_, h2⟩ | ⟨_, h2⟩
    · rcases h2 with h2 | h2 <;> cases h2
    · cases h2

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨h⟩
  let ca : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.A :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cb : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.B :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  let s := BinaryFan.mk (P := (CategoryTheory.Quotient.functor r).obj OMA.S_mo_201838.Vertex.C)
    ((CategoryTheory.Quotient.functor r).map ca) ((CategoryTheory.Quotient.functor r).map cb)
  have f := h.lift s
  induction f using Quot.ind with
  | _ p => exact OMA.noPath_C_P p

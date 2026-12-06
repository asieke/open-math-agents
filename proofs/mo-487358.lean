import OMAStatements.S_mo_487358

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun x => Eq.refl (OMA.S_mo_487358.l (OMA.S_mo_487358.t x)), rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  cases s with
  | inl u => simp [OMA.S_mo_487358.l, OMA.S_mo_487358.r] at hs
  | inr e => exact e.elim

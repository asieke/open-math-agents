import OMAStatements.S_mo_385284

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_385284.main := by
  intro I t₀ G _
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun P => ⟨P.target, fun t₁ s => inv (P.path s) ≫ P.path t₁, ?_, ?_⟩, ?_, ?_⟩
  · intro t; simp
  · intro t₂ t₁ s; simp
  · intro Γ
    cases Γ with
    | mk obj map map_id map_comp =>
      simp only [OMA.S_mo_385284.toPath]
      congr 1
      funext t₁ s
      rw [← map_comp t₁ s t₀]
      simp
  · intro P
    cases P with
    | mk target path path_zero =>
      simp only [OMA.S_mo_385284.toPath]
      congr 1
      funext t
      simp [path_zero]

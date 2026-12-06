import OMAStatements.S_mo_387137

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.Aux387137

universe v u w

section

variable {V : Type u} [Category.{v} V] [HasInitial V]

theorem ext_bot {A B : V} (e : A = ⊥_ V) (f g : A ⟶ B) : f = g := by
  subst e
  exact initialIsInitial.hom_ext f g

end

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

theorem unit_right {A : V} (e : A = 𝟙_ V) :
    (ρ_ A).inv ≫ A ◁ eqToHom e.symm ≫ eqToHom e ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  subst e
  simp [unitors_equal]

theorem unit_assoc {A : V} (e : A = 𝟙_ V) :
    (α_ A A A).inv ≫ (eqToHom e ▷ A ≫ (λ_ A).hom) ▷ A ≫ eqToHom e ▷ A ≫ (λ_ A).hom =
      A ◁ (eqToHom e ▷ A ≫ (λ_ A).hom) ≫ eqToHom e ▷ A ≫ (λ_ A).hom := by
  subst e
  simp [unitors_equal]

variable [HasInitial V]

theorem ext_left (h1 : ∀ X : V, IsInitial ((⊥_ V) ⊗ X)) {A X B : V} (e : A = ⊥_ V)
    (f g : A ⊗ X ⟶ B) : f = g := by
  subst e
  exact (h1 X).hom_ext f g

theorem ext_mid (h1 : ∀ X : V, IsInitial ((⊥_ V) ⊗ X)) (h2 : ∀ X : V, IsInitial (X ⊗ (⊥_ V)))
    {A P Q B : V} (e : A = ⊥_ V) (f g : P ⊗ (A ⊗ Q) ⟶ B) : f = g := by
  subst e
  exact (IsInitial.ofIso (h2 P)
    (whiskerLeftIso P (initialIsInitial.uniqueUpToIso (h1 Q)))).hom_ext f g

theorem ext_right (h2 : ∀ X : V, IsInitial (X ⊗ (⊥_ V)))
    {A P Q B : V} (e : A = ⊥_ V) (f g : P ⊗ (Q ⊗ A) ⟶ B) : f = g := by
  subst e
  exact (IsInitial.ofIso (h2 P)
    (whiskerLeftIso P (initialIsInitial.uniqueUpToIso (h2 Q)))).hom_ext f g

theorem exists_enriched (h1 : ∀ X : V, IsInitial ((⊥_ V) ⊗ X))
    (h2 : ∀ X : V, IsInitial (X ⊗ (⊥_ V))) {S : Type w} [DecidableEq S]
    (H : S → S → V) (Hxx : ∀ x, H x x = 𝟙_ V) (Hne : ∀ x y, x ≠ y → H x y = ⊥_ V) :
    ∃ C : EnrichedCategory V S, C.Hom = H := by
  refine ⟨{ Hom := H
            id := fun x => eqToHom (Hxx x).symm
            comp := fun x y z =>
              if h : x = y then
                eqToHom (h ▸ Hxx x : H x y = 𝟙_ V) ▷ H y z ≫ (λ_ (H y z)).hom ≫
                  eqToHom (by rw [h])
              else eqToHom (Hne x y h) ▷ H y z ≫ (h1 (H y z)).to (H x z)
            id_comp := ?_
            comp_id := ?_
            assoc := ?_ }, rfl⟩
  · intro x y
    rw [dif_pos rfl]
    simp
  · intro x y
    by_cases h : x = y
    · subst h
      rw [dif_pos rfl]
      simpa using unit_right (Hxx x)
    · exact ext_bot (Hne x y h) _ _
  · intro a b c d
    by_cases hab : a = b
    · by_cases hbc : b = c
      · by_cases hcd : c = d
        · subst hab hbc hcd
          simp only [dif_pos]
          simpa using unit_assoc (Hxx a)
        · exact ext_right h2 (Hne c d hcd) _ _
      · exact ext_mid h1 h2 (Hne b c hbc) _ _
    · exact ext_left h1 (Hne a b hab) _ _

end OMA.Aux387137

theorem OMA.solution : type_of% @OMA.S_mo_387137.main := by
  intro V _ _ _ h1 h2 S
  classical
  obtain ⟨C, hC⟩ := OMA.Aux387137.exists_enriched h1 h2
    (fun x y : S => if x = y then 𝟙_ V else ⊥_ V) (fun x => if_pos rfl) (fun x y h => if_neg h)
  refine ⟨C, fun x => ?_, fun x y h => ?_⟩
  · rw [hC]; exact if_pos rfl
  · rw [hC]; exact if_neg h

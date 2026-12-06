import OMAStatements.S_mo_413182

open CategoryTheory CategoryTheory.Limits OMA.S_mo_413182

theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  intro C _ _ _ X n
  have hone : perm X n 1 = 𝟙 _ := by
    apply Pi.hom_ext
    intro i
    simp [perm]
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), perm X n (σ * τ) = perm X n σ ≫ perm X n τ := by
    intro σ τ
    apply Pi.hom_ext
    intro i
    simp [perm]
  refine ⟨hone, hmul, ?_⟩
  let I := ULift.{u_2} (Equiv.Perm (Fin n))
  let a : (∐ fun _ : I => (∏ᶜ fun _ : Fin n => X)) ⟶ (∏ᶜ fun _ : Fin n => X) :=
    Sigma.desc (fun σ : I => perm X n σ.down)
  let b : (∐ fun _ : I => (∏ᶜ fun _ : Fin n => X)) ⟶ (∏ᶜ fun _ : Fin n => X) :=
    Sigma.desc (fun _ => 𝟙 _)
  refine ⟨coequalizer a b, coequalizer.π a b, ?_, ?_⟩
  · intro σ
    have h := Sigma.ι (fun _ : I => (∏ᶜ fun _ : Fin n => X)) ⟨σ⟩ ≫= coequalizer.condition a b
    simpa [a, b] using h
  · intro Y f hf
    have h : a ≫ f = b ≫ f := by
      apply Sigma.hom_ext
      intro σ
      simp [a, b, hf]
    refine ⟨coequalizer.desc f h, by simp, ?_⟩
    intro g hg
    apply coequalizer.hom_ext
    simp [hg]

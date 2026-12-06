import OMAStatements.S_mo_69497

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  letI : Module A k := Module.compHom k ε.toRingHom
  intro I
  have hsm : ∀ (a : A) (x : k), a • x = ε a * x := fun a x => rfl
  have key : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := by
    intro f c
    have h1 : f (algebraMap k A c • (1:k)) = algebraMap k A c • f 1 := f.map_smul _ _
    have h2 : algebraMap k A c • (1:k) = c := by
      rw [hsm]; simp
    rw [h2] at h1
    rw [h1, smul_eq_mul, Algebra.smul_def]
  have mem : ∀ f : k →ₗ[A] A, f 1 ∈ I := by
    intro f a
    have h1 : f (a • (1:k)) = a • f 1 := f.map_smul _ _
    rw [hsm, mul_one, key] at h1
    simpa using h1.symm
  let toF : I → (k →ₗ[A] A) := fun b =>
    { toFun := fun c => c • (b : A)
      map_add' := fun x y => add_smul _ _ _
      map_smul' := by
        intro a c
        have := b.2 a
        have e : a • c = ε a * c := rfl
        simp only [RingHom.id_apply, smul_eq_mul, e]
        rw [mul_smul, mul_smul_comm, this, smul_comm] }
  refine ⟨LinearEquiv.ofLinearMap
    { toFun := fun f => ⟨f 1, mem f⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    { toFun := toF
      map_add' := fun x y => by
        ext c; exact smul_add _ _ _
      map_smul' := fun c x => by
        ext d; exact smul_comm _ _ _ }
    ?_ ?_, fun f => rfl⟩
  · ext b
    show (1 : k) • (b : A) = b
    exact one_smul _ _
  · ext f c
    exact (key f c).symm

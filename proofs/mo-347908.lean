import OMAStatements.S_mo_347908

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm y S
  have hS : S = Finset.univ.image fun σ : L ≃ₐ[K] L => σ y := by
    refine Finset.image_congr fun σ _ => ?_
    show MvPolynomial.aeval (fun i => α (perm σ i)) g = σ (MvPolynomial.aeval (fun i => α i) g)
    rw [← AlgEquiv.coe_toAlgHom σ, MvPolynomial.comp_aeval_apply]
    simp only [AlgEquiv.coe_toAlgHom, hperm]
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  have hsplit : ((minpoly K y).map (algebraMap K L)).Splits := Normal.splits inferInstance y
  have hmonic : ((minpoly K y).map (algebraMap K L)).Monic := (minpoly.monic hint).map _
  have hsep : ((minpoly K y).map (algebraMap K L)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K y)
  have hnodup := Polynomial.nodup_roots hsep
  have hne : (minpoly K y).map (algebraMap K L) ≠ 0 := hmonic.ne_zero
  have hroots : ((minpoly K y).map (algebraMap K L)).roots.toFinset = S := by
    rw [hS]
    ext z
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    constructor
    · intro hz
      exact minpoly.exists_algEquiv_of_root' hint.isAlgebraic hz
    · rintro ⟨σ, rfl⟩
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hmain : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (Polynomial.X - Polynomial.C z) := by
    rw [← hroots]
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hmonic]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  refine ⟨hmain, fun P hP => ?_⟩
  exact Polynomial.map_injective _ (algebraMap K L).injective (hP.trans hmain.symm)

import OMAStatements.S_mo_136038

/-!
Counterexample: the purely inseparable quadratic extension `K = F(s)`, `s ^ 2 = t`, of
`F = 𝔽₂(t)`.  `Spec K ⟶ Spec F` is finite flat of rank two, both schemes are noetherian and
integral, but the only `F`-endomorphism of `K` is the identity: if `φ` fixes `F` then
`(φ s - s) ^ 2 = φ (s ^ 2) - s ^ 2 = 0` in characteristic two, so `φ s = s`.
-/

open AlgebraicGeometry CategoryTheory Polynomial

namespace Mo136038

/-- The base field `𝔽₂(t)`. -/
abbrev F : Type := RatFunc (ZMod 2)

/-- `t` is not a square in `𝔽₂(t)`: a square has even degree. -/
lemma not_sq (r : F) : r ^ 2 ≠ RatFunc.X := by
  intro h
  have hr : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  have h2 := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hr hr, RatFunc.intDegree_X] at h2
  omega

lemma tpoly_irreducible : Irreducible (X ^ 2 - C (RatFunc.X : F) : F[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

instance : Fact (Irreducible (X ^ 2 - C (RatFunc.X : F) : F[X])) := ⟨tpoly_irreducible⟩

lemma tpoly_monic : (X ^ 2 - C (RatFunc.X : F) : F[X]).Monic :=
  monic_X_pow_sub_C _ (by norm_num)

lemma tpoly_natDegree : (X ^ 2 - C (RatFunc.X : F) : F[X]).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- The purely inseparable quadratic extension `𝔽₂(t)(√t)`. -/
abbrev K : Type := AdjoinRoot (X ^ 2 - C (RatFunc.X : F) : F[X])

instance : Module.Finite F K := tpoly_monic.finite_adjoinRoot

lemma finrank_K : Module.finrank F K = 2 := by
  rw [(AdjoinRoot.powerBasis tpoly_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    tpoly_natDegree]

instance : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2

lemma root_sq :
    (AdjoinRoot.root (X ^ 2 - C (RatFunc.X : F) : F[X])) ^ 2 = algebraMap F K RatFunc.X := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (RatFunc.X : F) : F[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- Every ring endomorphism of `K` fixing `F` is the identity. -/
lemma endo_eq_id (φ : K →+* K) (h : φ.comp (algebraMap F K) = algebraMap F K) :
    φ = RingHom.id K := by
  let ψ : K →ₐ[F] K := { φ with commutes' := fun r => RingHom.congr_fun h r }
  have hψ : ψ = AlgHom.id F K := by
    apply AdjoinRoot.algHom_ext
    have h1 : ψ (AdjoinRoot.root (X ^ 2 - C (RatFunc.X : F) : F[X])) ^ 2 =
        (AdjoinRoot.root (X ^ 2 - C (RatFunc.X : F) : F[X])) ^ 2 := by
      rw [← map_pow, root_sq, AlgHom.commutes]
    have h2 : (ψ (AdjoinRoot.root (X ^ 2 - C (RatFunc.X : F) : F[X])) -
        AdjoinRoot.root (X ^ 2 - C (RatFunc.X : F) : F[X])) ^ 2 = 0 := by
      rw [sub_pow_char, h1, sub_self]
    have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
    simpa using sub_eq_zero.mp h3
  exact RingHom.ext fun x => AlgHom.congr_fun hψ x

end Mo136038

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro h
  have hfin : (CommRingCat.ofHom (algebraMap Mo136038.F Mo136038.K)).hom.Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  have hflat : (CommRingCat.ofHom (algebraMap Mo136038.F Mo136038.K)).hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Mo136038.F Mo136038.K))) :=
    (IsFinite.SpecMap_iff _).mpr hfin
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap Mo136038.F Mo136038.K))) :=
    Flat.SpecMap_iff.mpr hflat
  obtain ⟨σ, hσ, -, hne⟩ := h (Spec (.of Mo136038.K)) (Spec (.of Mo136038.F))
    (Spec.map (CommRingCat.ofHom (algebraMap Mo136038.F Mo136038.K))) (by
      intro y
      have h0 := Scheme.Hom.finrank_SpecMap_algebraMap Mo136038.F Mo136038.K y
      rw [Module.rankAtStalk_eq_finrank_of_free] at h0
      exact h0.trans Mo136038.finrank_K)
  obtain ⟨φ, rfl⟩ := Spec.map_surjective σ
  rw [← Spec.map_comp] at hσ
  have h1 := Spec.map_injective hσ
  have h2 : φ.hom.comp (algebraMap Mo136038.F Mo136038.K) =
      algebraMap Mo136038.F Mo136038.K := by
    have := congrArg CommRingCat.Hom.hom h1
    simpa using this
  have h3 : φ = 𝟙 _ := CommRingCat.hom_ext (Mo136038.endo_eq_id φ.hom h2)
  apply hne
  rw [h3]
  simp

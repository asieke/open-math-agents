import OMAStatements.S_mo_177195

open NumberField TensorProduct Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro claim
  let K := CyclotomicField 4 ℚ
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := ∅
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := 4) (K := ℚ)
  have hroot : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ K) (2 ^ 2) :=
    IsCyclotomicExtension.zeta_spec 4 ℚ K
  -- Transport the integral power basis along the empty-set integer equivalence.
  let pbInteger := hroot.integralPowerBasisOfPrimePow (p := 2) (k := 2)
  let equiv : (S.integer K) ≃ₐ[ℤ] 𝓞 K :=
    ((Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty (𝓞 K) K)).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 K) K))).restrictScalars ℤ
  let pb := pbInteger.map equiv.symm
  have hdim : 1 < pb.dim := by
    change 1 < (hroot.integralPowerBasisOfPrimePow (p := 2) (k := 2)).dim
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim]
    decide +kernel
  have hcycl : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ, add_comm] at h ⊢
    exact h
  have hmin : minpoly ℤ pb.gen = X ^ 2 + 1 := by
    change minpoly ℤ (equiv.symm pbInteger.gen) = _
    rw [minpoly.algEquiv_eq, show pbInteger.gen = hroot.toInteger from
      hroot.integralPowerBasisOfPrimePow_gen]
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) RingOfIntegers.coe_injective]
    exact (cyclotomic_eq_minpoly hroot (by decide)).symm.trans hcycl
  -- Evaluation at 1 gives the residue map to the field of two elements.
  have htwo : (2 : ZMod 2) = 0 := by decide +kernel
  have hresidue : aeval (1 : ZMod 2) (minpoly ℤ pb.gen) = 0 := by
    rw [hmin]
    simpa [one_add_one_eq_two] using htwo
  let _ : Algebra (S.integer K) (ZMod 2) := (pb.lift 1 hresidue).toRingHom.toAlgebra
  obtain ⟨m, _, ⟨e⟩⟩ := claim K S Set.finite_empty (ZMod 2)
  let x : (S.integer K) ⊗[ℤ] ZMod 2 := (1 + pb.gen) ⊗ₜ[ℤ] (1 : ZMod 2)
  have hgen : pb.gen ^ 2 + 1 = 0 := by
    have h := minpoly.aeval ℤ pb.gen
    rw [hmin] at h
    simpa using h
  have hsquare : (1 + pb.gen) ^ 2 = (2 : ℤ) • pb.gen := by
    rw [two_zsmul]
    linear_combination hgen
  have hx : x * x = 0 := by
    change ((1 + pb.gen) ⊗ₜ[ℤ] (1 : ZMod 2)) * ((1 + pb.gen) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_two, hsquare, TensorProduct.smul_tmul]
    have h : (2 : ℤ) • (1 : ZMod 2) = 0 := by
      rw [two_zsmul, one_add_one_eq_two, htwo]
    rw [h, TensorProduct.tmul_zero]
  -- In the product, every coordinate of the image of x must vanish.
  have hxzero : x = 0 := by
    apply e.injective
    rw [map_zero]
    funext j
    apply mul_self_eq_zero.mp
    exact congrFun ((map_mul e x x).symm.trans (by rw [hx, map_zero])) j
  -- The coefficient of the generator in x remains 1 after reduction modulo 2.
  let zeroIndex : Fin pb.dim := ⟨0, Nat.zero_lt_of_lt hdim⟩
  let oneIndex : Fin pb.dim := ⟨1, hdim⟩
  have hbzero : pb.basis zeroIndex = 1 := by rw [pb.basis_eq_pow]; exact pow_zero _
  have hbone : pb.basis oneIndex = pb.gen := by rw [pb.basis_eq_pow]; exact pow_one _
  have hne : zeroIndex ≠ oneIndex := by
    intro h
    have := congrArg Fin.val h
    exact Nat.zero_ne_one this
  let coord := pb.basis.coord oneIndex
  have hcoord : coord (1 + pb.gen) = 1 := by
    change pb.basis.coord oneIndex (1 + pb.gen) = 1
    rw [← hbzero, ← hbone, map_add]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_true, if_neg hne, zero_add]
  let proj : ((S.integer K) ⊗[ℤ] ZMod 2) →ₗ[ℤ] ZMod 2 :=
    (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp (TensorProduct.map coord LinearMap.id)
  have hproj : proj x = 1 := by
    change TensorProduct.lid ℤ (ZMod 2)
      (TensorProduct.map coord LinearMap.id ((1 + pb.gen) ⊗ₜ[ℤ] (1 : ZMod 2))) = 1
    rw [TensorProduct.map_tmul, hcoord, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]
  have hfalse : (1 : ZMod 2) = 0 := hproj.symm.trans (by rw [hxzero, map_zero])
  exact one_ne_zero hfalse

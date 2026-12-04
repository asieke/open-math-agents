import OMAStatements.S_arxiv_2501_06045

open TensorProduct Coalgebra

namespace OMA.S_arxiv_2501_06045

lemma scalar_iff_inf_ker_le {k H C : Type*} [Field k]
    [AddCommGroup H] [Module k H] [AddCommGroup C] [Module k C]
    (S : Submodule k H) (ε : H →ₗ[k] k) (f : H →ₗ[k] C)
    {u : H} (hu : u ∈ S) (hε : ε u = 1) :
    (∀ x ∈ S, f x = ε x • f u) ↔ S ⊓ LinearMap.ker ε ≤ LinearMap.ker f := by
  constructor
  · intro h x hx
    change x ∈ S ∧ x ∈ LinearMap.ker ε at hx
    rw [LinearMap.mem_ker, h x hx.1, LinearMap.mem_ker.mp hx.2, zero_smul]
  · intro h x hx
    have hy : x - ε x • u ∈ S ⊓ LinearMap.ker ε :=
      ⟨S.sub_mem hx (S.smul_mem _ hu), by
        change ε (x - ε x • u) = 0
        simp only [map_sub, map_smul, hε, smul_eq_mul, mul_one, sub_self]⟩
    have hz := LinearMap.mem_ker.mp (h hy)
    rw [map_sub, map_smul] at hz
    exact sub_eq_zero.mp hz

end OMA.S_arxiv_2501_06045

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  dsimp only
  let ε : H →ₗ[k] k := counit
  let unitImage := LinearMap.toSpanSingleton k C (π 1)
  have left :
      (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
        ∀ x ∈ A, π x = ε x • π 1 := by
    constructor
    · intro h x hx
      have commute :
          ε.lTensor C (π.toLinearMap.rTensor H (comul x)) =
            π.toLinearMap.rTensor k (ε.lTensor H (comul x)) := by
        exact LinearMap.congr_fun
          ((LinearMap.lTensor_comp_rTensor H π.toLinearMap ε).trans
            (LinearMap.rTensor_comp_lTensor H π.toLinearMap ε).symm) (comul x)
      have ht := congrArg (ε.lTensor C) (h x hx)
      rw [commute, lTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at ht
      simpa only [rid_tmul, one_smul, CoalgHom.toLinearMap_eq_coe, CoalgHom.coe_toLinearMap]
        using congrArg (TensorProduct.rid k C) ht
    · intro h x hx
      obtain ⟨z, hz⟩ := hA x hx
      have factor : π.toLinearMap.comp A.subtype = (unitImage.comp ε).comp A.subtype :=
        LinearMap.ext fun a => h a a.property
      calc
        π.toLinearMap.rTensor H (comul x) = (π.toLinearMap.comp A.subtype).rTensor H z := by
          rw [LinearMap.rTensor_comp_apply, hz]
        _ = unitImage.rTensor H (ε.rTensor H (comul x)) := by
          rw [factor, LinearMap.rTensor_comp_apply, hz, LinearMap.rTensor_comp_apply]
        _ = π 1 ⊗ₜ[k] x := by
          rw [rTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply_one]
  have right :
      (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
        ∀ x ∈ B, π x = ε x • π 1 := by
    constructor
    · intro h x hx
      have commute :
          ε.rTensor C (π.toLinearMap.lTensor H (comul x)) =
            π.toLinearMap.lTensor k (ε.rTensor H (comul x)) := by
        exact LinearMap.congr_fun
          ((LinearMap.rTensor_comp_lTensor H ε π.toLinearMap).trans
            (LinearMap.lTensor_comp_rTensor H ε π.toLinearMap).symm) (comul x)
      have ht := congrArg (ε.rTensor C) (h x hx)
      rw [commute, rTensor_counit_comul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at ht
      simpa only [lid_tmul, one_smul, CoalgHom.toLinearMap_eq_coe, CoalgHom.coe_toLinearMap]
        using congrArg (TensorProduct.lid k C) ht
    · intro h x hx
      obtain ⟨z, hz⟩ := hB x hx
      have factor : π.toLinearMap.comp B.subtype = (unitImage.comp ε).comp B.subtype :=
        LinearMap.ext fun b => h b b.property
      calc
        π.toLinearMap.lTensor H (comul x) = (π.toLinearMap.comp B.subtype).lTensor H z := by
          rw [LinearMap.lTensor_comp_apply, hz]
        _ = unitImage.lTensor H (ε.lTensor H (comul x)) := by
          rw [factor, LinearMap.lTensor_comp_apply, hz, LinearMap.lTensor_comp_apply]
        _ = x ⊗ₜ[k] π 1 := by
          rw [lTensor_counit_comul, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply_one]
  have hε : ε 1 = 1 := Bialgebra.counit_one
  exact ⟨left, right,
    fun h => left.trans
      (OMA.S_arxiv_2501_06045.scalar_iff_inf_ker_le A ε π.toLinearMap h hε),
    fun h => right.trans
      (OMA.S_arxiv_2501_06045.scalar_iff_inf_ker_le B ε π.toLinearMap h hε)⟩

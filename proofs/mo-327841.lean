import OMAStatements.S_mo_327841

open OMA.S_mo_327841

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  classical
  intro G V _ _ _ _ _ ρ _ H r hr
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (G ⧸ H)
  let _ : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let σ : Representation ℂ H V := ρ.comp H.subtype
  let P : Module.End ℂ V := (Nat.card H : ℂ)⁻¹ • σ.norm
  have hP : P = σ.averageMap := by
    simp only [P, Representation.norm, Representation.averageMap, GroupAlgebra.average,
      map_smul, map_sum, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
      invOf_eq_inv, Nat.card_eq_fintype_card]
  have hleft (h : H) : ρ (h : G) * P = P := by
    change σ h * ((Nat.card H : ℂ)⁻¹ • σ.norm) = _
    rw [Algebra.mul_smul_comm]
    exact congrArg ((Nat.card H : ℂ)⁻¹ • ·) (σ.self_comp_norm h)
  have hright (h : H) : P * ρ (h : G) = P := by
    change ((Nat.card H : ℂ)⁻¹ • σ.norm) * σ h = _
    rw [Algebra.smul_mul_assoc]
    exact congrArg ((Nat.card H : ℂ)⁻¹ • ·) (σ.norm_comp_self h)
  let C (a : G) := ρ a * P * ρ a⁻¹
  have hmul (a b : G) : C (a * b) = ρ a * C b * ρ a⁻¹ := by
    simp only [C, mul_inv_rev, map_mul, mul_assoc]
  -- Changing a representative multiplies it on the right by an element of H.
  have hcoset (a b : G) (hab : (a : G ⧸ H) = b) : C a = C b := by
    let h : H := ⟨a⁻¹ * b, QuotientGroup.eq.mp hab⟩
    have he : a * (h : G) = b := by simp [h]
    have hC : C h = P := by
      change ρ (h : G) * P * ρ (h : G)⁻¹ = P
      rw [hleft, ← Subgroup.coe_inv, hright]
    rw [← he, hmul, hC]
  let S := ∑ q : G ⧸ H, C (r q)
  have hS : ρ.asAlgebraHom (cosetAverage H r) = S := by
    simp only [cosetAverage, map_smul, map_sum, Representation.asAlgebraHom_single_one]
    change _ = ∑ q : G ⧸ H, ρ (r q) * P * ρ (r q)⁻¹
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [P, Representation.norm, σ, MonoidHom.comp_apply, Subgroup.subtype_apply,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, map_mul]
  have hconj (g : G) : ρ g * S * ρ g⁻¹ = S := by
    change ρ g * (∑ q : G ⧸ H, C (r q)) * ρ g⁻¹ = _
    simp only [Finset.mul_sum, Finset.sum_mul, ← hmul]
    calc
      (∑ q : G ⧸ H, C (g * r q)) = ∑ q : G ⧸ H, C (r (g • q)) := by
        apply Finset.sum_congr rfl
        intro q _
        apply hcoset
        rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hr q, hr (g • q)]
      _ = S := Equiv.sum_comp (MulAction.toPerm g) (fun q : G ⧸ H => C (r q))
  let T : ρ.IntertwiningMap ρ :=
    ⟨S, fun g => by
      change S * ρ g = ρ g * S
      simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using
        congrArg (fun f : Module.End ℂ V => f * ρ g) (hconj g).symm⟩
  obtain ⟨c, hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  have hcS : c • (1 : Module.End ℂ V) = S :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  -- Each conjugate has trace equal to the dimension of the invariant subspace.
  have htraceP : LinearMap.trace ℂ V P = (Module.finrank ℂ σ.invariants : ℂ) := by
    rw [hP]
    exact σ.isProj_averageMap.trace
  have htraceC (a : G) :
      LinearMap.trace ℂ V (C a) = (Module.finrank ℂ σ.invariants : ℂ) := by
    change LinearMap.trace ℂ V (ρ a * P * ρ a⁻¹) = _
    rw [LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, htraceP]
  have htraceS : LinearMap.trace ℂ V S =
      (H.index : ℂ) * (Module.finrank ℂ σ.invariants : ℂ) := by
    simp only [S, map_sum, htraceC, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  rw [hS]
  by_cases hd : Module.finrank ℂ V = 0
  · let _ : Subsingleton V := Module.finrank_zero_iff.mp hd
    exact Subsingleton.elim _ _
  · rw [← hcS]
    have hscalar := congrArg (LinearMap.trace ℂ V) hcS
    rw [map_smul, LinearMap.trace_one, smul_eq_mul, htraceS] at hscalar
    rw [show c = _ from (eq_div_iff (Nat.cast_ne_zero.mpr hd)).2 hscalar]

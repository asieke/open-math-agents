import OMAStatements.S_mo_375313

open NumberField groupCohomology OMA.S_mo_375313
open scoped nonZeroDivisors

namespace OMA.P_mo_375313

section

variable {K : Type} [Field K]

lemma unit_unique {x : K} (hx : x ≠ 0) {u v : (𝓞 K)ˣ}
    (h : ((u : 𝓞 K) : K) * x = ((v : 𝓞 K) : K) * x) : u = v :=
  Units.ext (RingOfIntegers.ext (mul_right_cancel₀ hx h))

lemma coe_unit_mul (u v : (𝓞 K)ˣ) :
    (((u * v : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) * ((v : 𝓞 K) : K) := by
  rw [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul]

variable [NumberField K]

lemma image_span (σ : K ≃ₐ[ℚ] K) (x : K) :
    σ '' (FractionalIdeal.spanSingleton (𝓞 K)⁰ x : Set K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (σ x) := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨σ • a, by simp only [Algebra.smul_def, map_mul]; rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(σ⁻¹ • b) • x, ⟨σ⁻¹ • b, rfl⟩, ?_⟩
    simp only [Algebra.smul_def, map_mul]
    congr 1
    change σ (σ⁻¹ (algebraMap (𝓞 K) K b)) = _
    exact σ.apply_symm_apply _

lemma span_eq_iff (x y : K) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ x = FractionalIdeal.spanSingleton (𝓞 K)⁰ y ↔
      ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * x = y := by
  rw [FractionalIdeal.spanSingleton_eq_spanSingleton]
  simp only [Units.smul_def, Algebra.smul_def]

lemma mem_inv_iff (x : Kˣ) :
    toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K ↔
      ∀ σ : K ≃ₐ[ℚ] K, ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * x = σ x := by
  change toPrincipalIdeal (𝓞 K) K x ∈ (toPrincipalIdeal (𝓞 K) K).range ∧ _ ↔ _
  simp only [MonoidHom.mem_range, exists_apply_eq_apply, true_and, coe_toPrincipalIdeal,
    image_span]
  refine forall_congr' fun σ => ?_
  rw [SetLike.coe_set_eq, eq_comm, span_eq_iff]

lemma coe_smul_unit (σ : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    (((σ • u : (𝓞 K)ˣ) : 𝓞 K) : K) = σ ((u : 𝓞 K) : K) := rfl

/-- `S = {x ∈ Kˣ | (x) ∈ P_K^G}`. -/
noncomputable abbrev S (K : Type) [Field K] [NumberField K] : Subgroup Kˣ :=
  (invariantPrincipalIdeals K).comap (toPrincipalIdeal (𝓞 K) K)

lemma mem_S (x : Kˣ) :
    x ∈ S K ↔ ∀ σ : K ≃ₐ[ℚ] K, ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * x = σ x :=
  mem_inv_iff x

/-- the unit `σ(s)/s`. -/
noncomputable def uf (s : S K) (σ : K ≃ₐ[ℚ] K) : (𝓞 K)ˣ :=
  ((mem_S (s : Kˣ)).1 s.2 σ).choose

lemma uf_spec (s : S K) (σ : K ≃ₐ[ℚ] K) :
    ((uf s σ : 𝓞 K) : K) * ((s : Kˣ) : K) = σ ((s : Kˣ) : K) :=
  ((mem_S (s : Kˣ)).1 s.2 σ).choose_spec

lemma uf_eq (s : S K) (σ : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ)
    (h : ((u : 𝓞 K) : K) * ((s : Kˣ) : K) = σ ((s : Kˣ) : K)) : uf s σ = u :=
  unit_unique (s : Kˣ).ne_zero ((uf_spec s σ).trans h.symm)

lemma uf_cocycle (s : S K) : IsMulCocycle₁ (uf s) := by
  intro σ τ
  apply uf_eq
  rw [coe_unit_mul, coe_smul_unit, mul_assoc, uf_spec, ← map_mul, uf_spec, AlgEquiv.mul_apply]

lemma uf_one (σ : K ≃ₐ[ℚ] K) : uf (1 : S K) σ = 1 := by
  apply uf_eq
  simp

lemma uf_mul (s t : S K) (σ : K ≃ₐ[ℚ] K) : uf (s * t) σ = uf s σ * uf t σ := by
  apply uf_eq
  rw [coe_unit_mul, Subgroup.coe_mul, Units.val_mul, mul_mul_mul_comm, uf_spec, uf_spec, map_mul]

/-- the cocycle `σ ↦ σ(s)/s`. -/
noncomputable def cocy (s : S K) : cocycles₁ (unitsRep K) :=
  cocyclesOfIsMulCocycle₁ (uf_cocycle s)

lemma cocy_apply (s : S K) (σ : K ≃ₐ[ℚ] K) : cocy s σ = Additive.ofMul (uf s σ) := rfl

lemma cocy_one : cocy (1 : S K) = 0 :=
  cocycles₁_ext fun σ => by rw [cocy_apply, uf_one]; rfl

lemma cocy_mul (s t : S K) : cocy (s * t) = cocy s + cocy t :=
  cocycles₁_ext fun σ => by rw [cocy_apply, uf_mul]; rfl

/-- `β : S → H¹(G, U)`. -/
noncomputable def beta (K : Type) [Field K] [NumberField K] :
    S K →* Multiplicative (groupCohomology (unitsRep K) 1) where
  toFun s := Multiplicative.ofAdd (H1π (unitsRep K) (cocy s))
  map_one' := by rw [cocy_one, map_zero]; rfl
  map_mul' s t := by rw [cocy_mul, map_add]; rfl

lemma beta_apply (s : S K) :
    beta K s = Multiplicative.ofAdd (H1π (unitsRep K) (cocy s)) := rfl

lemma beta_surjective [IsGalois ℚ K] : Function.Surjective (beta K) := by
  intro h
  refine H1_induction_on (C := fun h' => ∃ s, beta K s = Multiplicative.ofAdd h')
    (Multiplicative.toAdd h) ?_
  intro c
  have hc : IsMulCocycle₁ (fun σ : K ≃ₐ[ℚ] K => (Additive.toMul (c σ) : (𝓞 K)ˣ)) :=
    isMulCocycle₁_of_mem_cocycles₁ (M := (𝓞 K)ˣ) c.1 c.2
  let f : (K ≃ₐ[ℚ] K) → Kˣ := fun σ =>
    Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (Additive.toMul (c σ) : (𝓞 K)ˣ)
  have hf : IsMulCocycle₁ f := by
    intro σ τ
    apply Units.ext
    have := congrArg (fun u : (𝓞 K)ˣ => ((u : 𝓞 K) : K)) (hc σ τ)
    simp only [coe_unit_mul, coe_smul_unit] at this
    simp only [f, Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe]
    exact this
  obtain ⟨b, hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hb' : ∀ σ : K ≃ₐ[ℚ] K,
      (((Additive.toMul (c σ) : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) = σ (b : K) := by
    intro σ
    have := hb σ
    rw [div_eq_iff_eq_mul] at this
    have := congrArg (fun u : Kˣ => (u : K)) this
    simpa [f, AlgEquiv.smul_units_def, eq_comm] using this
  have hbS : b ∈ S K := (mem_S b).2 fun σ => ⟨_, hb' σ⟩
  refine ⟨⟨b, hbS⟩, ?_⟩
  rw [beta_apply]
  congr 2
  exact cocycles₁_ext fun σ => by rw [cocy_apply, uf_eq _ σ _ (hb' σ)]; rfl

lemma ker_iff [IsGalois ℚ K] (s : S K) :
    toPrincipalIdeal (𝓞 K) K (s : Kˣ) ∈ rationalPrincipalIdeals K ↔ IsMulCoboundary₁ (uf s) := by
  have hiff : ∀ q : ℚˣ,
      ((toPrincipalIdeal (𝓞 K) K).comp (Units.map (algebraMap ℚ K : ℚ →* K))) q =
        toPrincipalIdeal (𝓞 K) K (s : Kˣ) ↔
      ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * algebraMap ℚ K (q : ℚ) = ((s : Kˣ) : K) := by
    intro q
    rw [MonoidHom.comp_apply, toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal, span_eq_iff]
    rfl
  rw [rationalPrincipalIdeals, MonoidHom.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨z, hz⟩ := (hiff q).1 hq
    refine ⟨z, fun σ => (uf_eq s σ _ ?_).symm⟩
    rw [← hz, ← mul_assoc, ← coe_unit_mul, div_mul_cancel, coe_smul_unit, map_mul,
      AlgEquiv.commutes]
  · rintro ⟨v, hv⟩
    have hv0 : ((v : 𝓞 K) : K) ≠ 0 := by
      intro h
      have := congrArg (fun u : 𝓞 K => (u : K)) v.mul_inv
      simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_one] at this h
      rw [h, zero_mul] at this
      exact zero_ne_one this
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ (((s : Kˣ) : K) / ((v : 𝓞 K) : K)) =
        ((s : Kˣ) : K) / ((v : 𝓞 K) : K) := by
      intro σ
      have h1 := uf_spec s σ
      rw [← hv σ] at h1
      have h2 : (((σ • v / v : (𝓞 K)ˣ) : 𝓞 K) : K) * ((v : 𝓞 K) : K) = σ ((v : 𝓞 K) : K) := by
        rw [← coe_unit_mul, div_mul_cancel, coe_smul_unit]
      have hσv : σ ((v : 𝓞 K) : K) ≠ 0 := by
        rw [map_ne_zero]; exact hv0
      rw [map_div₀, div_eq_div_iff hσv hv0, ← h1, ← h2]
      ring
    obtain ⟨q0, hq0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 hfix
    have hq0ne : q0 ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, div_eq_zero_iff] at hq0
      rcases hq0 with h | h
      · exact (s : Kˣ).ne_zero h
      · exact hv0 h
    refine ⟨Units.mk0 q0 hq0ne, (hiff _).2 ⟨v, ?_⟩⟩
    rw [Units.val_mk0, hq0, mul_div_cancel₀ _ hv0]

/-- `γ : S → P_K^G / P_ℚ`. -/
noncomputable def gam (K : Type) [Field K] [NumberField K] :
    S K →* (invariantPrincipalIdeals K ⧸
      (rationalPrincipalIdeals K).subgroupOf (invariantPrincipalIdeals K)) :=
  (QuotientGroup.mk' _).comp
    ((toPrincipalIdeal (𝓞 K) K).subgroupComap (invariantPrincipalIdeals K))

lemma gam_surjective : Function.Surjective (gam K) := by
  intro q
  obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨⟨x, hx⟩, -⟩ := I.2
  have hxS : x ∈ S K := by
    change toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K
    rw [hx]
    exact I.2
  refine ⟨⟨x, hxS⟩, ?_⟩
  rw [gam, MonoidHom.comp_apply]
  congr 1
  exact Subtype.ext hx

lemma ker_eq [IsGalois ℚ K] : (gam K).ker = (beta K).ker := by
  ext s
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, gam, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  change toPrincipalIdeal (𝓞 K) K (s : Kˣ) ∈ rationalPrincipalIdeals K ↔ _
  rw [ker_iff, beta_apply, ofAdd_eq_one, H1π_eq_zero_iff]
  constructor
  · intro h
    exact (coboundariesOfIsMulCoboundary₁ h).2
  · intro h
    exact isMulCoboundary₁_of_mem_coboundaries₁ (uf s) h

end

end OMA.P_mo_375313

open OMA.P_mo_375313

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro K _ _ _
  let e' := (QuotientGroup.quotientKerEquivOfSurjective (gam K) gam_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective (beta K) beta_surjective))
  refine ⟨MulEquiv.toAdditiveLeft e', ?_⟩
  intro x hx c hc
  have hxS : x ∈ S K := hx
  have h1 : (QuotientGroup.mk ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ :
      invariantPrincipalIdeals K ⧸
        (rationalPrincipalIdeals K).subgroupOf (invariantPrincipalIdeals K)) =
      gam K ⟨x, hxS⟩ := rfl
  have h2 : (QuotientGroup.quotientKerEquivOfSurjective (gam K) gam_surjective).symm
      (gam K ⟨x, hxS⟩) = QuotientGroup.mk ⟨x, hxS⟩ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  have h3 : cocy ⟨x, hxS⟩ = c :=
    cocycles₁_ext fun σ => by rw [cocy_apply, uf_eq _ σ _ (hc σ)]; rfl
  change Multiplicative.toAdd (e' (QuotientGroup.mk ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩)) = _
  rw [h1]
  simp only [e', MulEquiv.trans_apply, h2, QuotientGroup.quotientMulEquivOfEq_mk]
  change Multiplicative.toAdd (beta K ⟨x, hxS⟩) = _
  rw [beta_apply, h3]
  rfl

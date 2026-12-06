import OMAStatements.S_mo_111881
open MvPowerSeries
namespace OMA.S_mo_111881

noncomputable def fτ : Fin 3 → AmbientSeries := ![X 0 + X 2 ^ 2, X 1, X 2]
noncomputable def fτ' : Fin 3 → AmbientSeries := ![X 0 - X 2 ^ 2, X 1, X 2]
noncomputable def fπ : Fin 3 → AmbientSeries := ![0, X 1, X 2]
noncomputable def fσ : Fin 3 → AmbientSeries := ![X 2 ^ 2, X 1, X 2]

theorem hτ : HasSubst (S := ℚ) fτ :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fτ]
theorem hτ' : HasSubst (S := ℚ) fτ' :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fτ']
theorem hπ : HasSubst (S := ℚ) fπ :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fπ]
theorem hσ : HasSubst (S := ℚ) fσ :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fσ]

theorem X_pow_mul (p q : ℕ) :
    (X 1 : AmbientSeries) ^ p * X 2 ^ q = monomial (Finsupp.single 1 p + Finsupp.single 2 q) 1 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial]; simp

theorem single_eq (d : Fin 3 →₀ ℕ) (h : d 0 = 0) :
    Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) = d := by
  ext i; fin_cases i <;> simp [h]

theorem coeff_prod_fπ (d : Fin 3 →₀ ℕ) (m : Fin 3 →₀ ℕ) (hm : m 0 = 0) :
    coeff m (d.prod fun s e => fπ s ^ e) = if d = m then 1 else 0 := by
  classical
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [fπ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  by_cases h0 : d 0 = 0
  · rw [h0, pow_zero, one_mul, X_pow_mul, single_eq d h0, coeff_monomial]
    by_cases h : d = m
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [zero_pow h0, zero_mul, zero_mul, map_zero, if_neg]
    rintro rfl; exact h0 hm

theorem coeff_subst_fπ (G : AmbientSeries) (m : Fin 3 →₀ ℕ) (hm : m 0 = 0) :
    coeff m (subst fπ G) = coeff m G := by
  classical
  rw [coeff_subst hπ, finsum_eq_single _ m]
  · rw [coeff_prod_fπ m m hm]; simp
  · intro d hd; rw [coeff_prod_fπ d m hm, if_neg hd]; simp

theorem subst_comp_eq {σ τ υ : Type*} {a : σ → MvPowerSeries τ ℚ} {b : τ → MvPowerSeries υ ℚ}
    {c : σ → MvPowerSeries υ ℚ} (ha : HasSubst a) (hb : HasSubst b) (hc : HasSubst c)
    (h : ∀ s, substAlgHom (R := ℚ) hb (a s) = c s) (f : MvPowerSeries σ ℚ) :
    substAlgHom (R := ℚ) hb (substAlgHom (R := ℚ) ha f) = substAlgHom (R := ℚ) hc f := by
  rw [substAlgHom_comp_substAlgHom_apply]
  have : (fun s => substAlgHom (R := ℚ) hb (a s)) = c := funext h
  subst this
  rfl

theorem substAlgHom_id {σ : Type*} (h : HasSubst (S := ℚ) (X : σ → MvPowerSeries σ ℚ))
    (f : MvPowerSeries σ ℚ) : substAlgHom (R := ℚ) h f = f := by
  rw [substAlgHom_apply, subst_self]; rfl

theorem star (F : AmbientSeries) : F - subst fσ F ∈ relationIdeal := by
  set G := substAlgHom (R := ℚ) hτ F with hG
  have h1 : (X 0 : AmbientSeries) ∣ G - subst fπ G := by
    rw [X_dvd_iff]
    intro m hm
    rw [map_sub, coeff_subst_fπ G m hm, sub_self]
  obtain ⟨H, hH⟩ := h1
  have h2 := congrArg (substAlgHom (R := ℚ) hτ') hH
  have e1 : substAlgHom (R := ℚ) hτ' G = F := by
    rw [hG]
    refine (subst_comp_eq hτ hτ' HasSubst.X ?_ F).trans (substAlgHom_id _ F)
    intro s
    fin_cases s
    · show substAlgHom (R := ℚ) hτ' (X 0 + X 2 ^ 2) = X 0
      rw [map_add, map_pow, substAlgHom_X, substAlgHom_X]; simp [fτ']
    · show substAlgHom (R := ℚ) hτ' (X 1) = X 1
      rw [substAlgHom_X]; simp [fτ']
    · show substAlgHom (R := ℚ) hτ' (X 2) = X 2
      rw [substAlgHom_X]; simp [fτ']
  have e2 : substAlgHom (R := ℚ) hτ' (subst fπ G) = subst fσ F := by
    have c1 : substAlgHom (R := ℚ) hπ G = substAlgHom (R := ℚ) hσ F := by
      rw [hG]
      refine subst_comp_eq hτ hπ hσ ?_ F
      intro s
      fin_cases s
      · show substAlgHom (R := ℚ) hπ (X 0 + X 2 ^ 2) = X 2 ^ 2
        rw [map_add, map_pow, substAlgHom_X, substAlgHom_X]; simp [fπ]
      · show substAlgHom (R := ℚ) hπ (X 1) = X 1
        rw [substAlgHom_X]; simp [fπ]
      · show substAlgHom (R := ℚ) hπ (X 2) = X 2
        rw [substAlgHom_X]; simp [fπ]
    have c2 : ∀ f : AmbientSeries, substAlgHom (R := ℚ) hτ' (substAlgHom (R := ℚ) hσ f) =
        substAlgHom (R := ℚ) hσ f := by
      intro f
      refine subst_comp_eq hσ hτ' hσ ?_ f
      intro s
      fin_cases s
      · show substAlgHom (R := ℚ) hτ' (X 2 ^ 2) = X 2 ^ 2
        rw [map_pow, substAlgHom_X]; simp [fτ']
      · show substAlgHom (R := ℚ) hτ' (X 1) = X 1
        rw [substAlgHom_X]; simp [fτ']
      · show substAlgHom (R := ℚ) hτ' (X 2) = X 2
        rw [substAlgHom_X]; simp [fτ']
    rw [← substAlgHom_apply hπ, c1, c2, substAlgHom_apply]
  rw [map_sub, map_mul, e1, e2, substAlgHom_X] at h2
  rw [h2]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [fτ']))

noncomputable def fΦ : Fin 3 → CoordinateSeries := ![X 1 ^ 2, X 0, X 1]
noncomputable def fΙ : Fin 2 → AmbientSeries := ![X 1, X 2]

theorem hΦ : HasSubst (S := ℚ) fΦ :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fΦ]
theorem hΙ : HasSubst (S := ℚ) fΙ :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fΙ]

noncomputable def Φ : AmbientSeries →ₐ[ℚ] CoordinateSeries := substAlgHom hΦ
noncomputable def Ι : CoordinateSeries →ₐ[ℚ] AmbientSeries := substAlgHom hΙ

theorem Φ_rel : ∀ x ∈ relationIdeal, Φ x = 0 := by
  intro x hx
  have : relationIdeal ≤ RingHom.ker Φ.toRingHom := by
    rw [relationIdeal, Ideal.span_le]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    have h0 : Φ (X 0) = X 1 ^ 2 := by
      simp only [Φ]; rw [substAlgHom_X]; simp [fΦ]
    have h2 : Φ (X 2) = X 1 := by
      simp only [Φ]; rw [substAlgHom_X]; simp [fΦ]
    simp [RingHom.mem_ker, h0, h2]
  exact this hx

noncomputable def Φbar : Ambient →ₐ[ℚ] CoordinateSeries :=
  Ideal.Quotient.liftₐ relationIdeal Φ Φ_rel

noncomputable def Ψ : CoordinateSeries →ₐ[ℚ] Ambient :=
  (Ideal.Quotient.mkₐ ℚ relationIdeal).comp Ι

theorem Φ_Ι (f : CoordinateSeries) : Φ (Ι f) = f := by
  refine (subst_comp_eq hΙ hΦ HasSubst.X ?_ f).trans (substAlgHom_id _ f)
  intro s
  fin_cases s
  · show substAlgHom (R := ℚ) hΦ (X 1) = X 0
    rw [substAlgHom_X]; simp [fΦ]
  · show substAlgHom (R := ℚ) hΦ (X 2) = X 1
    rw [substAlgHom_X]; simp [fΦ]

theorem Ι_Φ (F : AmbientSeries) : Ι (Φ F) = subst fσ F := by
  rw [← substAlgHom_apply hσ]
  refine subst_comp_eq hΦ hΙ hσ ?_ F
  intro s
  fin_cases s
  · show substAlgHom (R := ℚ) hΙ (X 1 ^ 2) = X 2 ^ 2
    rw [map_pow, substAlgHom_X]; simp [fΙ]
  · show substAlgHom (R := ℚ) hΙ (X 0) = X 1
    rw [substAlgHom_X]; simp [fΙ]
  · show substAlgHom (R := ℚ) hΙ (X 1) = X 2
    rw [substAlgHom_X]; simp [fΙ]

theorem Φbar_mk (F : AmbientSeries) : Φbar (Ideal.Quotient.mk relationIdeal F) = Φ F := rfl

theorem ΦbarΨ (f : CoordinateSeries) : Φbar (Ψ f) = f := by
  show Φbar (Ideal.Quotient.mk relationIdeal (Ι f)) = f
  rw [Φbar_mk, Φ_Ι]

theorem ΨΦbar (x : Ambient) : Ψ (Φbar x) = x := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Φbar_mk]
  show Ideal.Quotient.mk relationIdeal (Ι (Φ F)) = _
  rw [Ι_Φ, Ideal.Quotient.eq]
  have := star F
  rw [← Ideal.neg_mem_iff] at this
  simpa using this

noncomputable def ambientEquiv : Ambient ≃+* CoordinateSeries :=
  (AlgEquiv.ofAlgHom Φbar Ψ
    (AlgHom.ext ΦbarΨ) (AlgHom.ext ΨΦbar)).toRingEquiv

noncomputable def fΦ' : Fin 2 → CoordinateSeries := ![X 1 ^ 2, X 0]
theorem hΦ' : HasSubst (S := ℚ) fΦ' :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fΦ']

theorem Φ_rename (f : CoordinateSeries) :
    Φ (rename (Fin.castLE (by decide : 2 ≤ 3)) f) = subst fΦ' f := by
  rw [rename_eq_subst, ← substAlgHom_apply hΦ', ← substAlgHom_apply (HasSubst.X_comp _)]
  refine subst_comp_eq (HasSubst.X_comp _) hΦ hΦ' ?_ f
  intro s
  fin_cases s
  · show substAlgHom (R := ℚ) hΦ (X 0) = X 1 ^ 2
    rw [substAlgHom_X]; simp [fΦ]
  · show substAlgHom (R := ℚ) hΦ (X 1) = X 0
    rw [substAlgHom_X]; simp [fΦ]

theorem X_pow_mul2 (p q : ℕ) :
    (X 0 : CoordinateSeries) ^ q * X 1 ^ p = monomial (Finsupp.single 0 q + Finsupp.single 1 p) 1 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial]; simp

theorem coeff_prod_fΦ' (d m : Fin 2 →₀ ℕ) :
    coeff m (d.prod fun s e => fΦ' s ^ e) =
      if Finsupp.single 0 (d 1) + Finsupp.single 1 (2 * d 0) = m then 1 else 0 := by
  classical
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [fΦ', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_mul, mul_comm ((X 1 : CoordinateSeries) ^ (2 * d 0)), X_pow_mul2, coeff_monomial]
  by_cases h : Finsupp.single 0 (d 1) + Finsupp.single 1 (2 * d 0) = m
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem subst_fΦ'_injective : Function.Injective (subst (R := ℚ) fΦ') := by
  intro f g hfg
  have key : ∀ h : CoordinateSeries, ∀ d : Fin 2 →₀ ℕ,
      coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (2 * d 0)) (subst fΦ' h) = coeff d h := by
    intro h d
    classical
    rw [coeff_subst hΦ', finsum_eq_single _ d]
    · rw [coeff_prod_fΦ']; simp
    · intro d' hd'
      rw [coeff_prod_fΦ', if_neg, smul_zero]
      intro hh
      apply hd'
      have h0 := DFunLike.congr_fun hh 0
      have h1 := DFunLike.congr_fun hh 1
      simp at h0 h1
      ext i; fin_cases i <;> simp <;> omega
  ext d
  rw [← key f d, ← key g d, hfg]

noncomputable def fα (d : ℕ) : Fin 2 → CoordinateSeries := ![X 0 + X 1 ^ d, X 1]
noncomputable def fα' (d : ℕ) : Fin 2 → CoordinateSeries := ![X 0 - X 1 ^ d, X 1]

theorem hα (d : ℕ) (hd : d ≠ 0) : HasSubst (S := ℚ) (fα d) :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fα, hd]
theorem hα' (d : ℕ) (hd : d ≠ 0) : HasSubst (S := ℚ) (fα' d) :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fα', hd]

noncomputable def αEquiv (d : ℕ) (hd : d ≠ 0) : CoordinateSeries ≃+* CoordinateSeries :=
  (AlgEquiv.ofAlgHom (substAlgHom (R := ℚ) (hα d hd)) (substAlgHom (R := ℚ) (hα' d hd))
    (AlgHom.ext fun f => by
      refine (subst_comp_eq (hα' d hd) (hα d hd) HasSubst.X ?_ f).trans (substAlgHom_id _ f)
      intro s
      fin_cases s
      · show substAlgHom (R := ℚ) (hα d hd) (X 0 - X 1 ^ d) = X 0
        rw [map_sub, map_pow, substAlgHom_X, substAlgHom_X]; simp [fα]
      · show substAlgHom (R := ℚ) (hα d hd) (X 1) = X 1
        rw [substAlgHom_X]; simp [fα])
    (AlgHom.ext fun f => by
      refine (subst_comp_eq (hα d hd) (hα' d hd) HasSubst.X ?_ f).trans (substAlgHom_id _ f)
      intro s
      fin_cases s
      · show substAlgHom (R := ℚ) (hα' d hd) (X 0 + X 1 ^ d) = X 0
        rw [map_add, map_pow, substAlgHom_X, substAlgHom_X]; simp [fα']
      · show substAlgHom (R := ℚ) (hα' d hd) (X 1) = X 1
        rw [substAlgHom_X]; simp [fα'])).toRingEquiv

theorem αEquiv_apply (d : ℕ) (hd : d ≠ 0) (f : CoordinateSeries) :
    αEquiv d hd f = subst (fα d) f :=
  substAlgHom_apply (hα d hd) f

theorem αEquiv_X0 (d : ℕ) (hd : d ≠ 0) : αEquiv d hd (X 0) = X 0 + X 1 ^ d := by
  rw [αEquiv_apply, subst_X (hα d hd)]; simp [fα]

theorem X_pow_dvd_sub (d : ℕ) (hd : d ≠ 0) (f : CoordinateSeries) :
    (X 1 : CoordinateSeries) ^ d ∣ subst (fα d) f - f := by
  rw [X_pow_dvd_iff]
  intro m hm
  have hf : coeff m f = coeff m (subst (X : Fin 2 → CoordinateSeries) f) := by
    rw [subst_self]; rfl
  rw [map_sub, coeff_subst (hα d hd), hf, coeff_subst HasSubst.X]
  rw [sub_eq_zero]
  refine finsum_congr fun e => ?_
  congr 1
  have h1 : (X 1 : CoordinateSeries) ^ d ∣
      (e.prod fun s k => fα d s ^ k) - (e.prod fun s k => (X s : CoordinateSeries) ^ k) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp only [fα, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← sub_mul]
    refine Dvd.dvd.mul_right ?_ _
    have := sub_dvd_pow_sub_pow ((X 0 : CoordinateSeries) + X 1 ^ d) (X 0) (e 0)
    simpa using this
  have := (X_pow_dvd_iff.mp h1) m hm
  rw [map_sub, sub_eq_zero] at this
  exact this


theorem coordinates_apply (f : CoordinateSeries) :
    coordinates f = Ideal.Quotient.mk relationIdeal (rename (Fin.castLE (by decide : 2 ≤ 3)) f) :=
  rfl

noncomputable def fev : Fin 3 → CoordinateSeries := ![0, X 0, 0]
theorem hev : HasSubst (S := ℚ) fev :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [fev]

theorem no_sqrt (N : ℕ) (u : CoordinateSeries) : u * u ≠ X 0 ^ (2 * N + 1) := by
  intro h
  have ho : ((X 0 : CoordinateSeries) ^ (2 * N + 1)).order = ((2 * N + 1 : ℕ) : ℕ∞) := by
    rw [X_pow_eq, order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]
  have h1 := congrArg MvPowerSeries.order h
  rw [order_mul, ho] at h1
  generalize u.order = k at h1
  cases k with
  | top => rw [top_add] at h1; exact ENat.top_ne_natCast _ h1
  | coe k =>
    have : k + k = 2 * N + 1 := by exact_mod_cast h1
    omega

theorem X1_mem : (X 1 : CoordinateSeries) ∈ IsLocalRing.maximalIdeal CoordinateSeries := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem main_proof : (Function.Injective coordinates ∧
      Nonempty (Ambient ≃+* CoordinateSeries) ∧
      ∀ N : ℕ, ∃ α : CoordinateSeries ≃+* CoordinateSeries,
        (∀ a, α a - a ∈ (IsLocalRing.maximalIdeal CoordinateSeries) ^ (N + 1)) ∧
        ¬ ∃ β : Ambient ≃+* Ambient, ∀ a : CoordinateSeries,
          β (coordinates a) = coordinates (α a)) := by
  refine ⟨?_, ⟨ambientEquiv⟩, ?_⟩
  · intro f g h
    have h' := congrArg Φbar h
    rw [coordinates_apply, coordinates_apply, Φbar_mk, Φbar_mk, Φ_rename, Φ_rename] at h'
    exact subst_fΦ'_injective h'
  · intro N
    have hd : 2 * N + 1 ≠ 0 := by omega
    refine ⟨αEquiv (2 * N + 1) hd, ?_, ?_⟩
    · intro a
      obtain ⟨c, hc⟩ := X_pow_dvd_sub (2 * N + 1) hd a
      rw [αEquiv_apply, hc]
      refine Ideal.mul_mem_right _ _ ?_
      exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow X1_mem _)
    · rintro ⟨β, hβ⟩
      have h1 := hβ (X 0)
      have c0 : Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2) = 0 := rfl
      have c1 : Fin.castLE (by decide : 2 ≤ 3) (1 : Fin 2) = 1 := rfl
      rw [αEquiv_X0, coordinates_apply, coordinates_apply, rename_X, map_add, map_pow,
        rename_X, rename_X, c0, c1] at h1
      obtain ⟨W, hW⟩ := Ideal.Quotient.mk_surjective (β (Ideal.Quotient.mk relationIdeal (X 2)))
      have h2 : Ideal.Quotient.mk relationIdeal (X 0 : AmbientSeries) =
          (Ideal.Quotient.mk relationIdeal (X 2)) ^ 2 := by
        rw [← map_pow, Ideal.Quotient.eq]
        exact Ideal.subset_span (by simp)
      have h3 : Ideal.Quotient.mk relationIdeal (W ^ 2) =
          Ideal.Quotient.mk relationIdeal (X 0 + X 1 ^ (2 * N + 1)) := by
        calc Ideal.Quotient.mk relationIdeal (W ^ 2)
            = (Ideal.Quotient.mk relationIdeal W) ^ 2 := map_pow _ _ _
          _ = (β (Ideal.Quotient.mk relationIdeal (X 2))) ^ 2 := by rw [hW]
          _ = β ((Ideal.Quotient.mk relationIdeal (X 2)) ^ 2) := (map_pow _ _ _).symm
          _ = β (Ideal.Quotient.mk relationIdeal (X 0)) := by rw [h2]
          _ = _ := h1
      rw [Ideal.Quotient.eq, relationIdeal, Ideal.mem_span_singleton'] at h3
      obtain ⟨c, hc⟩ := h3
      have h4 := congrArg (substAlgHom (R := ℚ) hev) hc
      have e0 : substAlgHom (R := ℚ) hev (X 0) = 0 := by
        rw [substAlgHom_X]; simp [fev]
      have e1 : substAlgHom (R := ℚ) hev (X 1) = X 0 := by
        rw [substAlgHom_X]; simp [fev]
      have e2 : substAlgHom (R := ℚ) hev (X 2) = 0 := by
        rw [substAlgHom_X]; simp [fev]
      simp only [map_sub, map_mul, map_pow, map_add, e0, e1, e2] at h4
      apply no_sqrt N (substAlgHom (R := ℚ) hev W)
      simp at h4
      have h5 := sub_eq_zero.mp h4.symm
      rw [substAlgHom_apply, ← pow_two]
      exact h5

end OMA.S_mo_111881

theorem OMA.solution : type_of% @OMA.S_mo_111881.main := by
  exact OMA.S_mo_111881.main_proof

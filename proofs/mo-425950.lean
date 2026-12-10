import OMAStatements.S_mo_425950

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace OMA.FrobeniusDescent

variable {p : ℕ} [Fact p.Prime]

private abbrev PrimeField (p : ℕ) := ULift.{u} (ZMod p)
private abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (PrimeField.{u} p)

private noncomputable local instance (priority := 2000) closureModule (p : ℕ) [Fact p.Prime] :
    Module (PrimeField.{u} p) (Closure.{u} p) :=
  (inferInstance : Algebra (PrimeField.{u} p) (Closure.{u} p)).toModule

private lemma frobenius_fixed (x : Closure.{u} p) :
    frobenius (Closure.{u} p) p x = x ↔
      x ∈ Set.range (algebraMap (PrimeField.{u} p) (Closure.{u} p)) := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p (Closure.{u} p)).mp
      ((Subfield.mem_bot_iff_pow_eq_self (Closure.{u} p) p).mpr hx)
    exact ⟨n, (map_intCast _ n).trans hn⟩
  · rintro ⟨a, rfl⟩
    change algebraMap (PrimeField.{u} p) (Closure.{u} p) a ^ p =
      algebraMap (PrimeField.{u} p) (Closure.{u} p) a
    rw [← map_pow]
    exact congrArg (algebraMap (PrimeField.{u} p) (Closure.{u} p))
      (ULift.ext _ _ (ZMod.pow_card a.down))

private noncomputable def scalarFrobenius (p : ℕ) [Fact p.Prime] :
    Closure.{u} p →ₐ[PrimeField.{u} p] Closure.{u} p where
  toRingHom := frobenius _ p
  commutes' a := (frobenius_fixed _).mpr ⟨a, rfl⟩

variable (A : Type u) [CommRing A] [Algebra (PrimeField.{u} p) A]

private noncomputable abbrev tensorRing : CommRingCat.{u} :=
  @CommRingCat.of (Closure.{u} p ⊗[PrimeField.{u} p] A)
    (Algebra.TensorProduct.instCommRing (R := PrimeField.{u} p) (A := Closure.{u} p) (B := A))

private noncomputable def frobeniusTensor :=
  (Algebra.TensorProduct.map (scalarFrobenius p) (AlgHom.id (PrimeField.{u} p) A)).toRingHom

private noncomputable abbrev tensorInclusion :
    A →+* Closure.{u} p ⊗[PrimeField.{u} p] A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[PrimeField.{u} p] _).toRingHom

private lemma tensorInclusion_injective :
    Function.Injective (tensorInclusion (p := p) A) := by
  intro x y h
  let b := Module.Free.chooseBasis (PrimeField.{u} p) A
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply (algebraMap (PrimeField.{u} p) (Closure.{u} p)).injective
  have h' := congrArg (fun z => (b.baseChange (Closure.{u} p)).repr z i) h
  change (b.baseChange (Closure.{u} p)).repr (1 ⊗ₜ x) i =
    (b.baseChange (Closure.{u} p)).repr (1 ⊗ₜ y) i at h'
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using h'

variable {A}
variable {ι : Type u}

private lemma frobeniusTensor_tmul (x : Closure.{u} p) (y : A) :
    frobeniusTensor (p := p) A (x ⊗ₜ y) = frobenius (Closure.{u} p) p x ⊗ₜ y := rfl

private lemma frobeniusTensor_repr (b : Module.Basis ι (PrimeField.{u} p) A)
    (z : Closure.{u} p ⊗[PrimeField.{u} p] A) (i : ι) :
    (b.baseChange (Closure.{u} p)).repr (frobeniusTensor (p := p) A z) i =
      frobenius (Closure.{u} p) p ((b.baseChange (Closure.{u} p)).repr z i) := by
  let F := frobeniusTensor (p := p) A
  let σ := frobenius (Closure.{u} p) p
  let e := (b.baseChange (Closure.{u} p)).repr
  change e (F z) i = σ (e z i)
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero F, map_zero e, Finsupp.zero_apply, map_zero σ]
  | tmul x y =>
    change e (frobeniusTensor (p := p) A (x ⊗ₜ y)) i = σ (e (x ⊗ₜ y) i)
    rw [frobeniusTensor_tmul]
    change (b.baseChange (Closure.{u} p)).repr (σ x ⊗ₜ y) i =
      σ ((b.baseChange (Closure.{u} p)).repr (x ⊗ₜ y) i)
    simp only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul]
    rw [show σ (algebraMap (PrimeField.{u} p) (Closure.{u} p) (b.repr y i)) = _ from
      (scalarFrobenius p).commutes (b.repr y i)]
  | add x y hx hy =>
    rw [map_add F, map_add e, map_add e, Finsupp.add_apply, Finsupp.add_apply, map_add σ, hx, hy]

private lemma frobeniusTensor_fixed (z : Closure.{u} p ⊗[PrimeField.{u} p] A) :
    frobeniusTensor (p := p) A z = z ↔ z ∈ Set.range (tensorInclusion (p := p) A) := by
  constructor
  · intro h
    classical
    let b := Module.Free.chooseBasis (PrimeField.{u} p) A
    let r := (b.baseChange (Closure.{u} p)).repr z
    have hr (i) : ∃ a, algebraMap (PrimeField.{u} p) (Closure.{u} p) a = r i :=
      (frobenius_fixed (r i)).mp ((frobeniusTensor_repr b z i).symm.trans
        (congrArg (fun w => (b.baseChange (Closure.{u} p)).repr w i) h))
    choose c hc using hr
    let d := r.support.sum (fun i => Finsupp.single i (c i))
    refine ⟨b.repr.symm d, (b.baseChange (Closure.{u} p)).repr.injective ?_⟩
    apply Finsupp.ext
    intro i
    change (b.baseChange (Closure.{u} p)).repr (1 ⊗ₜ b.repr.symm d) i = r i
    simp only [Module.Basis.baseChange_repr_tmul, LinearEquiv.apply_symm_apply,
      Algebra.smul_def, mul_one]
    simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with hi
    · exact hc i
    · rw [map_zero]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  · rintro ⟨a, rfl⟩
    change frobeniusTensor (p := p) A (1 ⊗ₜ a) = 1 ⊗ₜ a
    rw [frobeniusTensor_tmul, map_one]

/-- A vector of least support with a normalized coefficient is fixed, since subtracting its
transform cancels that coefficient. Subtracting multiples of such vectors gives the induction. -/
private lemma stable_submodule {K : Type u} [Field K] {ι : Type u}
    (σ : K →+* K) (P Q : Submodule K (ι →₀ K))
    (hP : ∀ v ∈ P, v.mapRange σ (map_zero σ) ∈ P)
    (hQ : ∀ v ∈ P, v.mapRange σ (map_zero σ) = v → v ∈ Q) :
    P ≤ Q := by
  classical
  intro v
  generalize hn : v.support.card = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    intro hv
    by_cases hz : v = 0
    · subst v
      exact Q.zero_mem
    have hex : v.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he => hz (Finsupp.support_eq_empty.mp he))
    obtain ⟨i, hi⟩ := hex
    let H (m : ℕ) := ∃ w : ι →₀ K, w ∈ P ∧ w.support ⊆ v.support ∧ (∃ j, w j = 1) ∧
      w.support.card = m
    have hH : ∃ m, H m := by
      refine ⟨_, (v i)⁻¹ • v, P.smul_mem _ hv, Finsupp.support_smul, ⟨i, ?_⟩, rfl⟩
      simp [Finsupp.smul_apply, Finsupp.mem_support_iff.mp hi]
    obtain ⟨w, hw, hsub, ⟨j, hwj⟩, hcard⟩ := Nat.find_spec hH
    have hfix : w.mapRange σ (map_zero σ) = w := by
      by_contra hne
      let t := w - w.mapRange σ (map_zero σ)
      have ht : t ∈ P := P.sub_mem hw (hP w hw)
      have hsubt : t.support ⊆ w.support := by
        intro j hj
        by_contra hnot
        have hj0 := Finsupp.notMem_support_iff.mp hnot
        exact (Finsupp.mem_support_iff.mp hj) (by simp [t, hj0])
      have htj : t j = 0 := by simp [t, hwj]
      have htlt : t.support.card < w.support.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubt, fun he =>
          (Finsupp.mem_support_iff.mp (he.symm ▸ (Finsupp.mem_support_iff.mpr
            (show w j ≠ 0 by simp [hwj])))) htj⟩
      have htne : t ≠ 0 := fun he => hne ((sub_eq_zero.mp he).symm)
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun he => htne (Finsupp.support_eq_empty.mp he))
      apply (Nat.not_lt_of_ge (Nat.find_min' hH (m := ((t j)⁻¹ • t).support.card) ?_))
      · exact (Finset.card_le_card Finsupp.support_smul).trans_lt (hcard ▸ htlt)
      · refine ⟨_, P.smul_mem _ ht, Finsupp.support_smul.trans (hsubt.trans hsub), ⟨j, ?_⟩, rfl⟩
        simp [Finsupp.smul_apply, Finsupp.mem_support_iff.mp hj]
    let t := v - v j • w
    have ht : t ∈ P := P.sub_mem hv (P.smul_mem _ hw)
    have hsubt : t.support ⊆ v.support := by
      intro j hj
      by_contra hnot
      have hvj := Finsupp.notMem_support_iff.mp hnot
      have hwj := Finsupp.notMem_support_iff.mp (fun h => hnot (hsub h))
      exact (Finsupp.mem_support_iff.mp hj) (by simp [t, hvj, hwj])
    have hj : j ∈ v.support := hsub (Finsupp.mem_support_iff.mpr (by simp [hwj]))
    have htj : t j = 0 := by simp [t, hwj]
    have htlt : t.support.card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubt, fun he =>
        (Finsupp.mem_support_iff.mp (he.symm ▸ hj)) htj⟩
    have hmem := Q.add_mem (ih _ htlt (v := t) rfl ht) (Q.smul_mem (v j) (hQ w hw hfix))
    simpa [t] using hmem

private lemma frobeniusTensor_ideal
    {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [Algebra (PrimeField.{u} p) A]
    (I : Ideal (tensorRing (p := p) A))
    (hI : ∀ z ∈ I, frobeniusTensor (p := p) A z ∈ I) :
    Ideal.map (tensorInclusion (p := p) A) (Ideal.comap (tensorInclusion (p := p) A) I) = I := by
  let g := tensorInclusion (p := p) A
  let J := Ideal.map g (Ideal.comap g I)
  let b := Module.Free.chooseBasis (PrimeField.{u} p) A
  let e := (b.baseChange (Closure.{u} p)).repr
  let P := (I.restrictScalars (Closure.{u} p)).comap e.symm.toLinearMap
  let Q := (J.restrictScalars (Closure.{u} p)).comap e.symm.toLinearMap
  have he (z) : (e z).mapRange (frobenius (Closure.{u} p) p) (map_zero _) =
      e (frobeniusTensor (p := p) A z) :=
    Finsupp.ext fun i => (frobeniusTensor_repr b z i).symm
  have hpq : P ≤ Q := by
    apply stable_submodule (frobenius (Closure.{u} p) p)
    · intro v hv
      change e.symm v ∈ I at hv
      change e.symm (v.mapRange _ _) ∈ I
      rw [← e.apply_symm_apply v, he, e.symm_apply_apply]
      exact hI _ hv
    · intro v hv hfix
      change e.symm v ∈ I at hv
      change e.symm v ∈ J
      have hfix' := he (e.symm v)
      rw [e.apply_symm_apply, hfix] at hfix'
      obtain ⟨a, ha⟩ := (frobeniusTensor_fixed (e.symm v)).mp
        (e.injective (hfix'.symm.trans (e.apply_symm_apply v).symm))
      rw [← ha]
      exact Ideal.mem_map_of_mem g (show g a ∈ I by rw [ha]; exact hv)
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
  intro z hz
  have hz' := hpq (show e z ∈ P by change e.symm (e z) ∈ I; simpa only [e.symm_apply_apply])
  change e.symm (e z) ∈ J at hz'
  simpa only [e.symm_apply_apply] using hz'

private lemma frobeniusTensor_factor {D : Type u} [CommRing D]
    (h : D →+* Closure.{u} p ⊗[PrimeField.{u} p] A)
    (hh : (frobeniusTensor (p := p) A).comp h = h) :
    ∃ h₀ : D →+* A, (tensorInclusion (p := p) A).comp h₀ = h := by
  let g := tensorInclusion (p := p) A
  let e := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he => tensorInclusion_injective A (congrArg Subtype.val he),
      g.rangeRestrict_surjective⟩
  have hmem (a : D) : h a ∈ g.range :=
    (frobeniusTensor_fixed (h a)).mp (congrArg (fun k : D →+* _ => k a) hh)
  refine ⟨e.symm.toRingHom.comp (h.codRestrict g.range hmem), ?_⟩
  apply RingHom.ext
  intro a
  exact congrArg Subtype.val (e.apply_symm_apply (h.codRestrict g.range hmem a))

open OMA.S_mo_425950
open Scheme

private noncomputable abbrev baseChange {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :=
  pullback (closureToPrimeField p) y

private noncomputable abbrev projection {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    baseChange y ⟶ Y := pullback.snd _ _

private noncomputable abbrev baseProjection {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    baseChange y ⟶ closureSpec.{u} p := pullback.fst _ _

private lemma closureFrobenius_over :
    closureFrobenius.{u} p ≫ closureToPrimeField p = closureToPrimeField p := by
  change Spec.map (CommRingCat.ofHom (scalarFrobenius p).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) (Closure.{u} p))) =
    Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) (Closure.{u} p)))
  rw [← Spec.map_comp]
  apply Spec.map_inj.mpr
  apply CommRingCat.hom_ext
  exact RingHom.ext (scalarFrobenius p).commutes

private noncomputable def action {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    baseChange y ⟶ baseChange y :=
  pullback.lift (baseProjection y ≫ closureFrobenius p) (projection y)
    (by rw [Category.assoc, closureFrobenius_over, pullback.condition])

@[simp]
private lemma action_projection {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    action y ≫ projection y = projection y := pullback.lift_snd _ _ _

@[simp]
private lemma action_baseProjection {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    action y ≫ baseProjection y = baseProjection y ≫ closureFrobenius p :=
  pullback.lift_fst _ _ _

private noncomputable def changeMap {U Y : Scheme.{u}}
    {a : U ⟶ primeFieldSpec.{u} p} {y : Y ⟶ primeFieldSpec.{u} p}
    (m : U ⟶ Y) (hm : m ≫ y = a) : baseChange a ⟶ baseChange y :=
  pullback.lift (baseProjection a) (projection a ≫ m)
    (by rw [Category.assoc, hm, pullback.condition])

@[simp]
private lemma changeMap_projection {U Y : Scheme.{u}}
    {a : U ⟶ primeFieldSpec.{u} p} {y : Y ⟶ primeFieldSpec.{u} p}
    (m : U ⟶ Y) (hm : m ≫ y = a) :
    changeMap m hm ≫ projection y = projection a ≫ m := pullback.lift_snd _ _ _

@[simp]
private lemma changeMap_baseProjection {U Y : Scheme.{u}}
    {a : U ⟶ primeFieldSpec.{u} p} {y : Y ⟶ primeFieldSpec.{u} p}
    (m : U ⟶ Y) (hm : m ≫ y = a) :
    changeMap m hm ≫ baseProjection y = baseProjection a := pullback.lift_fst _ _ _

private lemma action_changeMap {U Y : Scheme.{u}}
    {a : U ⟶ primeFieldSpec.{u} p} {y : Y ⟶ primeFieldSpec.{u} p}
    (m : U ⟶ Y) (hm : m ≫ y = a) :
    action a ≫ changeMap m hm = changeMap m hm ≫ action y := by
  apply pullback.hom_ext
  · simp only [Category.assoc, changeMap_baseProjection, action_baseProjection,
      reassoc_of% (changeMap_baseProjection m hm)]
  · simp only [Category.assoc, action_projection, changeMap_projection,
      reassoc_of% (action_projection a)]

private lemma changeMap_isPullback {U Y : Scheme.{u}}
    {a : U ⟶ primeFieldSpec.{u} p} {y : Y ⟶ primeFieldSpec.{u} p}
    (m : U ⟶ Y) (hm : m ≫ y = a) :
    IsPullback (changeMap m hm) (projection a) (projection y) m := by
  apply IsPullback.of_right
    (h₁₂ := baseProjection y) (h₂₂ := y) (v₁₃ := closureToPrimeField p)
  · simpa only [hm, changeMap_baseProjection] using
      (IsPullback.of_hasPullback (closureToPrimeField p) a)
  · simp
  · exact (IsPullback.of_hasPullback (closureToPrimeField p) y)

private lemma projection_flat_surjective :
    Flat (closureToPrimeField.{u} p) ∧ Surjective (closureToPrimeField.{u} p) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) (Closure.{u} p)))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) (Closure.{u} p))))
  apply (flat_and_surjective_SpecMap_iff _).mpr
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

private lemma projection_epi {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) :
    Epi (projection y) := by
  have := (projection_flat_surjective.{u} (p := p)).1
  have := (projection_flat_surjective.{u} (p := p)).2
  exact Flat.epi_of_flat_of_surjective (projection y)


private noncomputable abbrev affineBase (A : Type u) [CommRing A]
    [Algebra (PrimeField.{u} p) A] : Spec (CommRingCat.of A) ⟶ primeFieldSpec.{u} p :=
  Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) A))

private noncomputable abbrev affineIso (A : Type u) [CommRing A]
    [Algebra (PrimeField.{u} p) A] :
    baseChange (affineBase (p := p) A) ≅ Spec (tensorRing (p := p) A) :=
  pullbackSpecIso (PrimeField.{u} p) (Closure.{u} p) A

private noncomputable abbrev affineProjection (A : Type u) [CommRing A]
    [Algebra (PrimeField.{u} p) A] :
    Spec (tensorRing (p := p) A) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (tensorInclusion (p := p) A))

private noncomputable abbrev affineAction (A : Type u) [CommRing A]
    [Algebra (PrimeField.{u} p) A] :
    Spec (tensorRing (p := p) A) ⟶ Spec (tensorRing (p := p) A) :=
  Spec.map (CommRingCat.ofHom (frobeniusTensor (p := p) A))

private lemma affineIso_projection :
    (affineIso (p := p) A).inv ≫ projection (affineBase (p := p) A) =
      affineProjection (p := p) A :=
  pullbackSpecIso_inv_snd (PrimeField.{u} p) (Closure.{u} p) A

private lemma affineIso_action :
    affineAction (p := p) A ≫ (affineIso (p := p) A).inv =
      (affineIso (p := p) A).inv ≫ action (affineBase (p := p) A) := by
  let y := affineBase (p := p) A
  let j := (affineIso (p := p) A).inv
  let σ := affineAction (p := p) A
  let inc : CommRingCat.of (Closure.{u} p) ⟶ tensorRing (p := p) A :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have h₁ : j ≫ baseProjection y = Spec.map inc :=
    pullbackSpecIso_inv_fst (PrimeField.{u} p) (Closure.{u} p) A
  have h₂ : j ≫ projection y = affineProjection (p := p) A := affineIso_projection
  change σ ≫ j = j ≫ action y
  apply pullback.hom_ext
  · change (σ ≫ j) ≫ baseProjection y = (j ≫ action y) ≫ baseProjection y
    rw [Category.assoc σ, h₁, Category.assoc j, action_baseProjection, reassoc_of% h₁]
    change Spec.map (CommRingCat.ofHom (frobeniusTensor (p := p) A)) ≫ Spec.map inc =
      Spec.map inc ≫ Spec.map (CommRingCat.ofHom (scalarFrobenius p).toRingHom)
    simp only [← Spec.map_comp]
    apply Spec.map_inj.mpr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact frobeniusTensor_tmul x 1
  · change (σ ≫ j) ≫ projection y = (j ≫ action y) ≫ projection y
    rw [Category.assoc σ, h₂, Category.assoc j, action_projection, h₂]
    change Spec.map (CommRingCat.ofHom (frobeniusTensor (p := p) A)) ≫
      Spec.map (CommRingCat.ofHom (tensorInclusion (p := p) A)) = Spec.map _
    rw [← Spec.map_comp]
    apply Spec.map_inj.mpr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (frobeniusTensor_fixed _).mpr ⟨a, rfl⟩

private structure AffinePresentation {Y : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p) where
  ring : CommRingCat.{u}
  algebra : Algebra (PrimeField.{u} p) ring
  baseIso : Spec ring ≅ Y
  extensionIso : letI := algebra
    Spec (tensorRing (p := p) (ring : Type u)) ≅ baseChange y
  projection_eq : letI := algebra
    extensionIso.hom ≫ projection y = affineProjection (p := p) (ring : Type u) ≫ baseIso.hom
  action_eq : letI := algebra
    affineAction (p := p) (ring : Type u) ≫ extensionIso.hom = extensionIso.hom ≫ action y

private noncomputable def affinePresentation {Y : Scheme.{u}} [IsAffine Y]
    (y : Y ⟶ primeFieldSpec.{u} p) : AffinePresentation y := by
  let R := Scheme.Γ.obj (op Y)
  let i : Spec R ≅ Y := Y.isoSpec.symm
  let r : CommRingCat.of (PrimeField.{u} p) ⟶ R := Spec.preimage (i.hom ≫ y)
  letI inst : Algebra (PrimeField.{u} p) (R : Type u) := r.hom.toAlgebra
  let a := affineBase (p := p) (R : Type u)
  let k := affineIso (p := p) (R : Type u)
  have hi : i.hom ≫ y = a := (Spec.map_preimage _).symm
  have hIso : IsIso (changeMap i.hom hi) :=
    (changeMap_isPullback i.hom hi).isIso_fst_of_isIso
  let j := @asIso Scheme _ _ _ (changeMap i.hom hi) hIso
  refine ⟨R, inst, i, k.symm ≪≫ j, ?_, ?_⟩
  · change (k.inv ≫ changeMap i.hom hi) ≫ projection y = _
    rw [Category.assoc, changeMap_projection]
    exact (reassoc_of% (affineIso_projection (p := p) (A := (R : Type u)))) i.hom
  · change affineAction (p := p) (R : Type u) ≫ (k.inv ≫ changeMap i.hom hi) =
      (k.inv ≫ changeMap i.hom hi) ≫ action y
    rw [← Category.assoc, affineIso_action, Category.assoc, action_changeMap, Category.assoc]

private lemma affine_saturated_open
    (U : Set (PrimeSpectrum (tensorRing (p := p) A))) (hU : IsOpen U)
    (hInv : ∀ x ∈ Uᶜ, PrimeSpectrum.comap (frobeniusTensor (p := p) A) x ∈ Uᶜ) :
    ∃ V : Set (PrimeSpectrum A), IsOpen V ∧
      PrimeSpectrum.comap (tensorInclusion (p := p) A) ⁻¹' V = U := by
  let I := PrimeSpectrum.vanishingIdeal Uᶜ
  let J := I.comap (tensorInclusion (p := p) A)
  have hI : ∀ z ∈ I, frobeniusTensor (p := p) A z ∈ I := by
    intro z hz
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun x hx =>
      (PrimeSpectrum.mem_vanishingIdeal _ _).mp hz _ (hInv x hx)
  have hmap := frobeniusTensor_ideal I hI
  refine ⟨(PrimeSpectrum.zeroLocus (J : Set A))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  rw [Set.preimage_compl, PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span]
  change (PrimeSpectrum.zeroLocus (Ideal.map (tensorInclusion (p := p) A) J : Set _))ᶜ = U
  rw [show Ideal.map (tensorInclusion (p := p) A) J = I from hmap,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hU.isClosed_compl.closure_eq, compl_compl]

private lemma affine_open_preimage {Y Z : Scheme.{u}} [IsAffine Y]
    (y : Y ⟶ primeFieldSpec.{u} p) (f : baseChange y ⟶ Z) (hf : action y ≫ f = f)
    (W : Z.Opens) :
    ∃ V : Y.Opens, ∀ x : baseChange y, projection y x ∈ V ↔ f x ∈ W := by
  let e := affinePresentation y
  letI : Algebra (PrimeField.{u} p) (e.ring : Type u) := e.algebra
  let g := e.extensionIso.hom ≫ f
  have hg : affineAction (p := p) (e.ring : Type u) ≫ g = g := by
    dsimp only [g]
    rw [← Category.assoc, e.action_eq, Category.assoc, hf]
  let U : Set (PrimeSpectrum (tensorRing (p := p) (e.ring : Type u))) := g ⁻¹' (W : Set Z)
  obtain ⟨V, hV, hVeq⟩ := affine_saturated_open U (W.2.preimage g.continuous) (by
    intro x hx hx'
    let t : Spec (tensorRing (p := p) (e.ring : Type u)) := x
    have he := congrArg (fun m : Spec (tensorRing (p := p) (e.ring : Type u)) ⟶ Z =>
      m t) hg
    have hmem : g t ∈ W := (congrArg (fun z : Z => z ∈ W) he).mp hx'
    exact hx hmem)
  refine ⟨⟨e.baseIso.inv ⁻¹' V, hV.preimage e.baseIso.inv.continuous⟩, ?_⟩
  intro x
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (C := TopCat) e.extensionIso.hom.base).2 x
  have h := congrArg (fun m : _ ⟶ Y => m t) e.projection_eq
  simp only [Scheme.Hom.comp_apply] at h
  change e.baseIso.inv (projection y (e.extensionIso.hom t)) ∈ V ↔ f (e.extensionIso.hom t) ∈ W
  rw [h, ← Scheme.Hom.comp_apply, e.baseIso.hom_inv_id]
  exact Set.ext_iff.mp hVeq t

private lemma affine_descend {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    (y : Y ⟶ primeFieldSpec.{u} p) (f : baseChange y ⟶ Z) (hf : action y ≫ f = f) :
    ∃ q : Y ⟶ Z, projection y ≫ q = f := by
  let e := affinePresentation y
  letI : Algebra (PrimeField.{u} p) (e.ring : Type u) := e.algebra
  let g := e.extensionIso.hom ≫ f ≫ Z.isoSpec.hom
  have hg : affineAction (p := p) (e.ring : Type u) ≫ g = g := by
    dsimp only [g]
    rw [← Category.assoc, e.action_eq, Category.assoc, reassoc_of% hf]
  obtain ⟨r, hr⟩ := Spec.map_surjective g
  have hr' : (frobeniusTensor (p := p) (e.ring : Type u)).comp r.hom = r.hom := by
    have he : affineAction (p := p) (e.ring : Type u) ≫ Spec.map r = Spec.map r := by rw [hr, hg]
    change Spec.map (CommRingCat.ofHom (frobeniusTensor (p := p) (e.ring : Type u))) ≫
      Spec.map r = Spec.map r at he
    rw [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  obtain ⟨q, hq⟩ := frobeniusTensor_factor r.hom hr'
  let q' : Γ(Z, ⊤) ⟶ e.ring := CommRingCat.ofHom q
  let i' : e.ring ⟶ tensorRing (p := p) (e.ring : Type u) :=
    CommRingCat.ofHom (tensorInclusion (p := p) (e.ring : Type u))
  have hqi : q' ≫ i' = r := CommRingCat.hom_ext hq
  refine ⟨e.baseIso.inv ≫ Spec.map q' ≫ Z.isoSpec.inv, ?_⟩
  rw [← cancel_epi e.extensionIso.hom, ← cancel_mono Z.isoSpec.hom]
  simp only [Category.assoc]
  rw [← Category.assoc e.extensionIso.hom (projection y), e.projection_eq,
    Category.assoc, Iso.hom_inv_id_assoc]
  have hc : (Spec.map q' ≫ Z.isoSpec.inv) ≫ Z.isoSpec.hom = Spec.map q' := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = Spec.map i' ≫ Spec.map q' := congrArg (fun k => Spec.map i' ≫ k) hc
    _ = g := (Spec.map_comp q' i').symm.trans ((congrArg Spec.map hqi).trans hr)


/-- The inverse image of an open under an invariant map is saturated on each affine chart
of the model. The flat projection is a quotient map, so this open descends globally. -/
private lemma open_preimage {Y Z : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p)
    (f : baseChange y ⟶ Z) (hf : action y ≫ f = f) (W : Z.Opens) :
    ∃ V : Y.Opens, ∀ x : baseChange y, projection y x ∈ V ↔ f x ∈ W := by
  let V : Set Y := projection y '' (f ⁻¹' (W : Set Z))
  have heq : (projection y) ⁻¹' V = f ⁻¹' (W : Set Z) := by
    ext x
    constructor
    · rintro ⟨x', hx', hxx'⟩
      obtain ⟨i, t, ht⟩ := Y.affineCover.exists_eq (projection y x)
      let m := Y.affineCover.f i
      let a := m ≫ y
      let n := changeMap m (a := a) rfl
      have hn := changeMap_isPullback m (a := a) rfl
      have h' : action a ≫ (n ≫ f) = n ≫ f := by
        rw [← Category.assoc, action_changeMap, Category.assoc, hf]
      obtain ⟨V', hV'⟩ := affine_open_preimage a (n ≫ f) h' W
      obtain ⟨s, hs, hst⟩ := Scheme.exists_preimage_of_isPullback hn x t ht.symm
      obtain ⟨s', hs', hst'⟩ := Scheme.exists_preimage_of_isPullback hn x' t (hxx'.trans ht.symm)
      have hmem : projection a s' ∈ V' := (hV' s').mpr (by
        change f (n s') ∈ W
        rw [show n s' = x' from hs']
        exact hx')
      change f x ∈ W
      rw [← show n s = x from hs]
      exact (hV' s).mp (by
        rw [show projection a s = t from hst, ← show projection a s' = t from hst']
        exact hmem)
    · intro hx
      exact ⟨x, hx, rfl⟩
  have : Flat (closureToPrimeField.{u} p) := (projection_flat_surjective.{u} (p := p)).1
  have : Surjective (closureToPrimeField.{u} p) := (projection_flat_surjective.{u} (p := p)).2
  have : QuasiCompact (closureToPrimeField.{u} p) := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap (PrimeField.{u} p) (Closure.{u} p))))
    infer_instance
  refine ⟨⟨V, (Flat.isQuotientMap_of_surjective (projection y)).isCoinducing.isOpen_preimage.mp ?_⟩, ?_⟩
  · rw [heq]
    exact W.2.preimage f.continuous
  · intro x
    exact Set.ext_iff.mp heq x

private lemma glue_descents {Y Z : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p)
    (f : baseChange y ⟶ Z) (C : Y.OpenCover)
    (hlocal : ∀ i : C.I₀, ∃ g : C.X i ⟶ Z,
      projection (C.f i ≫ y) ≫ g = changeMap (C.f i) rfl ≫ f) :
    ∃ g : Y ⟶ Z, projection y ≫ g = f := by
  choose g hg using hlocal
  have hcompat (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ g i =
      pullback.snd (C.f i) (C.f j) ≫ g j := by
    let l := pullback.fst (C.f i) (C.f j)
    let r := pullback.snd (C.f i) (C.f j)
    let a := l ≫ C.f i ≫ y
    have hr : r ≫ C.f j ≫ y = a := by
      dsimp [r, a, l]
      rw [pullback.condition_assoc]
    let m := changeMap l (a := a) rfl
    let n := changeMap r hr
    have hmn : m ≫ changeMap (C.f i) rfl = n ≫ changeMap (C.f j) rfl := by
      apply pullback.hom_ext
      · simp only [Category.assoc, changeMap_baseProjection, m, n]
      · change (m ≫ changeMap (C.f i) rfl) ≫ projection y =
          (n ≫ changeMap (C.f j) rfl) ≫ projection y
        simp only [Category.assoc, changeMap_projection,
          reassoc_of% (changeMap_projection l (a := a) rfl),
          reassoc_of% (changeMap_projection r hr), m, n, l, r, pullback.condition]
    have := projection_epi a
    rw [← cancel_epi (projection a)]
    change projection a ≫ l ≫ g i = projection a ≫ r ≫ g j
    rw [← reassoc_of% (changeMap_projection l (a := a) rfl),
      ← reassoc_of% (changeMap_projection r hr), hg, hg]
    simpa only [Category.assoc, m, n] using congrArg (fun k => k ≫ f) hmn
  let d := C.glueMorphisms g hcompat
  have hd (i : C.I₀) : pullback.fst (projection y) (C.f i) ≫ projection y ≫ d =
      pullback.fst (projection y) (C.f i) ≫ f := by
    let hpb := changeMap_isPullback (y := y) (a := C.f i ≫ y) (C.f i) rfl
    apply (cancel_epi hpb.isoPullback.hom).mp
    rw [hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_fst_assoc,
      reassoc_of% (changeMap_projection (y := y) (a := C.f i ≫ y) (C.f i) rfl)]
    change projection (C.f i ≫ y) ≫ C.f i ≫ C.glueMorphisms g hcompat =
      changeMap (C.f i) rfl ≫ f
    rw [C.ι_glueMorphisms, hg]
  exact ⟨d, Scheme.Cover.hom_ext (C.pullback₁ (projection y)) _ _ hd⟩

private lemma descend {Y Z : Scheme.{u}} (y : Y ⟶ primeFieldSpec.{u} p)
    (f : baseChange y ⟶ Z) (hf : action y ≫ f = f) :
    ∃ g : Y ⟶ Z, projection y ≫ g = f := by
  classical
  choose V hV using fun W : Z.affineOpens => open_preimage y f hf W.1
  have : Surjective (closureToPrimeField.{u} p) := (projection_flat_surjective.{u} (p := p)).2
  have hc : TopologicalSpace.IsOpenCover V := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨t, rfl⟩ := (projection y).surjective x
    obtain ⟨W, hW⟩ := Z.isBasis_affineOpens.isOpenCover.exists_mem (f t)
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨W, (hV W t).mpr hW⟩
  let C := Y.openCoverOfIsOpenCover _ (Y.isBasis_affineOpens.isOpenCover_mem_and_le hc)
  apply glue_descents y f C
  intro i
  let W := i.1.2.1
  let m := C.f i
  let a := m ≫ y
  let n := changeMap m (a := a) rfl
  have : IsAffine (C.X i) := i.2.1
  have : IsAffine W.toScheme := i.1.2.2
  have hG : Set.range (n ≫ f) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f (n x) ∈ W
    apply (hV i.1.2 (n x)).mp
    rw [← Scheme.Hom.comp_apply, changeMap_projection, Scheme.Hom.comp_apply]
    exact i.2.2 (show m (projection a x) ∈ i.1.1 from (projection a x).2)
  let G := IsOpenImmersion.lift W.ι (n ≫ f) hG
  have hfac : G ≫ W.ι = n ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hGinv : action a ≫ G = G := by
    rw [← cancel_mono W.ι, Category.assoc, hfac, ← Category.assoc,
      action_changeMap, Category.assoc, hf]
  obtain ⟨g, hg⟩ := affine_descend a G hGinv
  exact ⟨g ≫ W.ι, by rw [← Category.assoc, hg, hfac]⟩


private noncomputable def modelIso {Y : Over (primeFieldSpec.{u} p)}
    {X : Over (closureSpec.{u} p)} (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    baseChange Y.hom ≅ X.left :=
  pullbackSymmetry _ _ ≪≫ (Over.forget _).mapIso e

private lemma modelIso_base {Y : Over (primeFieldSpec.{u} p)}
    {X : Over (closureSpec.{u} p)} (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    (modelIso e).hom ≫ X.hom = baseProjection Y.hom := by
  change (pullbackSymmetry _ _).hom ≫ e.hom.left ≫ X.hom = _
  rw [Over.w]
  exact pullbackSymmetry_hom_comp_snd _ _

private lemma modelIso_inv_projection {Y : Over (primeFieldSpec.{u} p)}
    {X : Over (closureSpec.{u} p)} (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    (modelIso e).inv ≫ projection Y.hom =
      e.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p) := by
  change (e.inv.left ≫ (pullbackSymmetry _ _).inv) ≫ projection Y.hom = _
  rw [Category.assoc, pullbackSymmetry_inv_comp_snd]

private lemma modelIso_action {Y : Over (primeFieldSpec.{u} p)}
    {X : Over (closureSpec.{u} p)} (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X)
    (φ : X.left ⟶ X.left) (hφ : IsModelFrobenius p e φ) :
    action Y.hom ≫ (modelIso e).hom = (modelIso e).hom ≫ φ := by
  have hbase : (modelIso e).inv ≫ baseProjection Y.hom = X.hom := by
    rw [← modelIso_base e, Iso.inv_hom_id_assoc]
  have he : (modelIso e).inv ≫ action Y.hom = φ ≫ (modelIso e).inv := by
    apply pullback.hom_ext
    · change _ ≫ baseProjection Y.hom = _ ≫ baseProjection Y.hom
      rw [Category.assoc, action_baseProjection, ← Category.assoc, hbase,
        Category.assoc, hbase, hφ.2]
    · change _ ≫ projection Y.hom = _ ≫ projection Y.hom
      rw [Category.assoc, action_projection, Category.assoc, modelIso_inv_projection]
      exact hφ.1.symm
  calc
    action Y.hom ≫ (modelIso e).hom =
        (modelIso e).hom ≫ ((modelIso e).inv ≫ action Y.hom) ≫ (modelIso e).hom := by
      simp [← Category.assoc]
    _ = (modelIso e).hom ≫ φ := by rw [he]; simp [Category.assoc]

private lemma descend_iso {Y Z : Over (primeFieldSpec.{u} p)}
    (e : baseChange Y.hom ≅ baseChange Z.hom)
    (hbase : e.hom ≫ baseProjection Z.hom = baseProjection Y.hom)
    (hact : action Y.hom ≫ e.hom = e.hom ≫ action Z.hom) : Nonempty (Y ≅ Z) := by
  have hinv : action Z.hom ≫ e.inv = e.inv ≫ action Y.hom := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hact, Iso.inv_hom_id_assoc]
  obtain ⟨f, hf⟩ := descend Y.hom (e.hom ≫ projection Z.hom)
    (by rw [← Category.assoc, hact, Category.assoc, action_projection])
  obtain ⟨g, hg⟩ := descend Z.hom (e.inv ≫ projection Y.hom)
    (by rw [← Category.assoc, hinv, Category.assoc, action_projection])
  have := projection_epi Y.hom
  have := projection_epi Z.hom
  have hfg : f ≫ g = 𝟙 Y.left := by
    rw [← cancel_epi (projection Y.hom), ← Category.assoc, hf,
      Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  have hgf : g ≫ f = 𝟙 Z.left := by
    rw [← cancel_epi (projection Z.hom), ← Category.assoc, hg,
      Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]
  refine ⟨Over.isoMk ⟨f, g, hfg, hgf⟩ ?_⟩
  rw [← cancel_epi (projection Y.hom), ← Category.assoc, hf, Category.assoc]
  change e.hom ≫ pullback.snd _ _ ≫ Z.hom = pullback.snd _ _ ≫ Y.hom
  rw [← pullback.condition, ← Category.assoc, hbase, pullback.condition]

end OMA.FrobeniusDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_425950 OMA.FrobeniusDescent

theorem OMA.solution : type_of% @OMA.S_mo_425950.main := by
  intro p hp Y Z X eY eZ h
  obtain ⟨φ, hY, hZ⟩ := h
  let i := modelIso eY
  let j := modelIso eZ
  have hb : j.inv ≫ baseProjection Z.hom = X.hom := by
    rw [← modelIso_base eZ, Iso.inv_hom_id_assoc]
  have hj : φ ≫ j.inv = j.inv ≫ action Z.hom := by
    rw [← cancel_mono j.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, modelIso_action eZ φ hZ, Iso.inv_hom_id_assoc]
  apply descend_iso (i ≪≫ j.symm)
  · change (i.hom ≫ j.inv) ≫ baseProjection Z.hom = _
    rw [Category.assoc, hb]
    exact modelIso_base eY
  · change action Y.hom ≫ i.hom ≫ j.inv = (i.hom ≫ j.inv) ≫ action Z.hom
    rw [← Category.assoc, modelIso_action eY φ hY, Category.assoc, hj, ← Category.assoc]

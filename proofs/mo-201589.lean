import OMAStatements.S_mo_201589

open Polynomial

namespace OMAHelp

abbrev R := Polynomial ℂ

noncomputable abbrev f : Polynomial R := X * (X - C (X : R))

lemma f_monic : f.Monic := monic_X.mul (monic_X_sub_C _)

abbrev A := AdjoinRoot f

noncomputable def ev (a : R) (ha : f.eval a = 0) : A →ₐ[R] R :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId R R) a (by simpa using ha)

lemma ev_root (a : R) (ha : f.eval a = 0) : ev a ha (AdjoinRoot.root f) = a := by
  simp [ev]

lemma sub_mem_span (a : R) (ha : f.eval a = 0) (x : A) :
    x - algebraMap R A (ev a ha x) ∈ Ideal.span {AdjoinRoot.root f - algebraMap R A a} := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := p)
    have h1 : AdjoinRoot.mk f p - algebraMap R A (p.eval a) =
        (AdjoinRoot.root f - algebraMap R A a) * AdjoinRoot.mk f q := by
      have := congrArg (AdjoinRoot.mk f) hq
      simpa [map_sub, map_mul] using this
    have h2 : ev a ha (AdjoinRoot.mk f p) = p.eval a := by
      simp [ev]
    rw [h2, h1]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

lemma ker_le (a : R) (ha : f.eval a = 0) (x : A) (hx : ev a ha x = 0) :
    x ∈ Ideal.span {AdjoinRoot.root f - algebraMap R A a} := by
  simpa [hx] using sub_mem_span a ha x

lemma mem_ker (a : R) (ha : f.eval a = 0) (x : A)
    (hx : x ∈ Ideal.span {AdjoinRoot.root f - algebraMap R A a}) : ev a ha x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  simp only [map_mul, map_sub, ev_root, AlgHom.commutes]
  simp

lemma h0 : f.eval (0 : R) = 0 := by simp [f]
lemma hX : f.eval (X : R) = 0 := by simp [f]

noncomputable abbrev I : Ideal A := Ideal.span {AdjoinRoot.root f - algebraMap R A 0}
noncomputable abbrev J : Ideal A := Ideal.span {AdjoinRoot.root f - algebraMap R A X}

lemma quot_bij (a : R) (ha : f.eval a = 0) :
    Function.Bijective (algebraMap R (A ⧸ Ideal.span {AdjoinRoot.root f - algebraMap R A a})) := by
  set K := Ideal.span {AdjoinRoot.root f - algebraMap R A a}
  let φ : A ⧸ K →ₐ[R] R := Ideal.Quotient.liftₐ K (ev a ha) (fun x hx => mem_ker a ha x hx)
  refine ⟨?_, ?_⟩
  · have : Function.LeftInverse φ (algebraMap R (A ⧸ K)) := fun r => φ.commutes r
    exact this.injective
  · intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨ev a ha y, ?_⟩
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ K), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    have := K.neg_mem (sub_mem_span a ha y)
    rwa [neg_sub] at this

lemma quot_flat (a : R) (ha : f.eval a = 0) :
    Module.Flat R (A ⧸ Ideal.span {AdjoinRoot.root f - algebraMap R A a}) :=
  Module.Flat.of_linearEquiv
    (AlgEquiv.ofBijective (Algebra.ofId R _) (quot_bij a ha)).symm.toLinearEquiv

lemma root_mul : AdjoinRoot.root f * (AdjoinRoot.root f - algebraMap R A X) = 0 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, eval₂_mul, eval₂_X, eval₂_sub, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact h

lemma inf_eq : I ⊓ J = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxI, hxJ⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
  have h1 := mem_ker X hX _ hxJ
  simp only [map_mul, ev_root, sub_zero, map_zero] at h1
  have h2 : ev X hX c = 0 := (mul_eq_zero.mp h1).resolve_right X_ne_zero
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp (ker_le X hX c h2)
  simp only [map_zero, sub_zero, Ideal.mem_bot]
  rw [mul_assoc, mul_comm _ (AdjoinRoot.root f), root_mul, mul_zero]

end OMAHelp

open OMAHelp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  have : Module.Free R A := Module.Free.of_basis (AdjoinRoot.powerBasis' f_monic).basis
  have : Module.Finite R A := Module.Finite.of_basis (AdjoinRoot.powerBasis' f_monic).basis
  have injI := (quot_bij 0 h0).1
  have injJ := (quot_bij X hX).1
  have injA : Function.Injective (algebraMap R A) := by
    intro x y hxy
    apply injI
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ I), IsScalarTower.algebraMap_apply R A (A ⧸ I), hxy]
  have hmem : algebraMap R A X ∈ I ⊔ J := by
    have : algebraMap R A X =
        (AdjoinRoot.root f - algebraMap R A 0) - (AdjoinRoot.root f - algebraMap R A X) := by
      simp
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
      (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hflat := h A I J injA inf_eq injI injJ (quot_flat 0 h0) (quot_flat X hX)
    ⟨X, X_ne_zero, hmem⟩
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A ⧸ (I ⊔ J))
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero : (X : R) ≠ 0))
  have h1 : (1 : A ⧸ (I ⊔ J)) = 0 := by
    apply hreg
    show (X : R) • (1 : A ⧸ (I ⊔ J)) = (X : R) • 0
    rw [smul_zero, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply R A (A ⧸ (I ⊔ J)),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  rw [← map_one (Ideal.Quotient.mk (I ⊔ J)), Ideal.Quotient.eq_zero_iff_mem] at h1
  let ε : A →+* ℂ := (Polynomial.evalRingHom 0).comp (ev 0 h0).toRingHom
  have hc : ∀ r, ev 0 h0 (AdjoinRoot.of f r) = r := fun r => (ev 0 h0).commutes r
  have hle : I ⊔ J ≤ RingHom.ker ε := by
    refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff] <;>
      simp [ε, ev_root, RingHom.mem_ker, hc]
  have := hle h1
  simp [RingHom.mem_ker] at this

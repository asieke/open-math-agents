import OMAStatements.S_mo_190931

namespace OMA.S_mo_190931
universe u
variable {A : Type u} [CommRing A]

lemma ker_prime (x : Point A) : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime _

/-- the point A → Frac(A/p) -/
noncomputable def fracPoint (p : Ideal A) [p.IsPrime] : Point A where
  K := FractionRing (A ⧸ p)
  map := (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)

lemma ker_fracPoint (p : Ideal A) [p.IsPrime] : RingHom.ker (fracPoint p).map = p := by
  ext a
  show (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))) (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
  rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))),
    Ideal.Quotient.eq_zero_iff_mem]

/-- lift of y.map to A/p when p = ker y.map -/
def qlift (p : Ideal A) (y : Point A) (h : p = RingHom.ker y.map) : A ⧸ p →+* y.K :=
  Ideal.Quotient.lift p y.map (fun a ha => by rw [h] at ha; exact ha)

lemma qlift_inj (p : Ideal A) (y : Point A) (h : p = RingHom.ker y.map) :
    Function.Injective (qlift p y h) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, h]
  exact ha

lemma qlift_mk (p : Ideal A) (y : Point A) (h : p = RingHom.ker y.map) (a : A) :
    qlift p y h (Ideal.Quotient.mk p a) = y.map a := rfl

lemma cs_gen (p : Ideal A) [p.IsPrime] (x y : Point A) (hx : p = RingHom.ker x.map) (hy : p = RingHom.ker y.map) : commonSource x y := by
  have hx' := qlift_inj p x hx
  have hy' := qlift_inj p y hy
  refine ⟨fracPoint p, (IsFractionRing.lift hx' : FractionRing (A ⧸ p) →+* x.K), (IsFractionRing.lift hy' : FractionRing (A ⧸ p) →+* y.K), ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    show IsFractionRing.lift hx' (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p a)) = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  · refine RingHom.ext fun a => ?_
    show IsFractionRing.lift hy' (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p a)) = _
    rw [IsFractionRing.lift_algebraMap]; rfl

lemma cs_of_ker (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) : commonSource x y := by
  have := ker_prime x
  exact cs_gen (RingHom.ker x.map) x y rfl h

lemma ker_of_cs (x y : Point A) (h : commonSource x y) : RingHom.ker x.map = RingHom.ker y.map := by
  obtain ⟨z, i, j, hi, hj⟩ := h
  have h1 := RingHom.ker_comp_of_injective z.map (f := i) i.injective
  have h2 := RingHom.ker_comp_of_injective z.map (f := j) j.injective
  rw [hi] at h1
  rw [hj] at h2
  rw [h1, h2]

lemma ker_of_ct (x y : Point A) (h : commonTarget x y) : RingHom.ker x.map = RingHom.ker y.map := by
  obtain ⟨z, i, j, hi, hj⟩ := h
  have h1 := RingHom.ker_comp_of_injective x.map (f := i) i.injective
  have h2 := RingHom.ker_comp_of_injective y.map (f := j) j.injective
  rw [hi] at h1
  rw [hj] at h2
  rw [← h1, ← h2]

lemma ct_gen (p : Ideal A) [p.IsPrime] (x y : Point A) (hx : p = RingHom.ker x.map) (hy : p = RingHom.ker y.map) : commonTarget x y := by
  have hx' := qlift_inj p x hx
  have hy' := qlift_inj p y hy
  letI : Algebra (A ⧸ p) x.K := (qlift p x hx).toAlgebra
  letI : Algebra (A ⧸ p) y.K := (qlift p y hy).toAlgebra
  haveI : Nontrivial (TensorProduct (A ⧸ p) x.K y.K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (A ⧸ p) x.K y.K hx' hy'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct (A ⧸ p) x.K y.K)
  letI : Field (TensorProduct (A ⧸ p) x.K y.K ⧸ m) := Ideal.Quotient.field m
  let q : TensorProduct (A ⧸ p) x.K y.K →+* TensorProduct (A ⧸ p) x.K y.K ⧸ m := Ideal.Quotient.mk m
  let ι1 : x.K →+* TensorProduct (A ⧸ p) x.K y.K := (Algebra.TensorProduct.includeLeft (R := A ⧸ p) (S := A ⧸ p) (A := x.K) (B := y.K)).toRingHom
  let ι2 : y.K →+* TensorProduct (A ⧸ p) x.K y.K := (Algebra.TensorProduct.includeRight (R := A ⧸ p) (A := x.K) (B := y.K)).toRingHom
  have key : ∀ a : A, ι1 (x.map a) = ι2 (y.map a) := by
    intro a
    have e1 : ι1 (algebraMap (A ⧸ p) x.K (Ideal.Quotient.mk p a)) = algebraMap (A ⧸ p) (TensorProduct (A ⧸ p) x.K y.K) (Ideal.Quotient.mk p a) :=
      (Algebra.TensorProduct.includeLeft (R := A ⧸ p) (S := A ⧸ p) (A := x.K) (B := y.K)).commutes _
    have e2 : ι2 (algebraMap (A ⧸ p) y.K (Ideal.Quotient.mk p a)) = algebraMap (A ⧸ p) (TensorProduct (A ⧸ p) x.K y.K) (Ideal.Quotient.mk p a) :=
      (Algebra.TensorProduct.includeRight (R := A ⧸ p) (A := x.K) (B := y.K)).commutes _
    exact e1.trans e2.symm
  refine ⟨⟨TensorProduct (A ⧸ p) x.K y.K ⧸ m, (q.comp ι1).comp x.map⟩, q.comp ι1, q.comp ι2, rfl, ?_⟩
  refine RingHom.ext fun a => ?_
  show q (ι2 (y.map a)) = q (ι1 (x.map a))
  rw [key]

lemma ct_of_ker (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) : commonTarget x y := by
  have := ker_prime x
  exact ct_gen (RingHom.ker x.map) x y rfl h

def kerMap (A : Type u) [CommRing A] : Quotient (kernelSetoid A) → PrimeSpectrum A :=
  Quotient.lift (fun x => (⟨RingHom.ker x.map, ker_prime x⟩ : PrimeSpectrum A)) (fun x y h => by
    apply PrimeSpectrum.ext
    exact h)

lemma kerMap_bij (A : Type u) [CommRing A] : Function.Bijective (kerMap A) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    intro h
    apply Quotient.sound
    exact congrArg PrimeSpectrum.asIdeal h
  · intro P
    haveI := P.isPrime
    refine ⟨Quotient.mk _ (fracPoint P.asIdeal), ?_⟩
    apply PrimeSpectrum.ext
    exact ker_fracPoint P.asIdeal

end OMA.S_mo_190931

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  refine ⟨fun x y => ⟨⟨OMA.S_mo_190931.ker_of_cs x y, OMA.S_mo_190931.cs_of_ker x y⟩, ⟨OMA.S_mo_190931.ker_of_ct x y, OMA.S_mo_190931.ct_of_ker x y⟩⟩, ?_⟩
  exact ⟨Equiv.ofBijective _ (OMA.S_mo_190931.kerMap_bij A), fun x => rfl⟩

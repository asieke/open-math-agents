import Mathlib

/-!
# How to describe the closure of a sub-group functor of a group scheme

Source: https://mathoverflow.net/questions/253906
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Let `G` be an affine group scheme over a field `k`, let `H : Aff/k → Gp` be a group functor and
`i : H → G` a monomorphism of group functors. The closure `H̄` of `H` is the smallest (closed)
subgroup of `G` containing `H`. Main question: can one describe `H̄` as a functor,
`H̄(X) = {g ∈ G(X) | ...}`, using only the functorial descriptions of `G` and `H`?
Is there a meta-reason against it? Is the group property needed, or does the same work for any
scheme (with good properties) and any subfunctor of its functor of points?

## Encoding

* `Aff/k` is the opposite of the category `CommAlgCat k` of commutative `k`-algebras, so functors
  on `Aff/k` are functors `CommAlgCat k ⥤ _`.
* `G = Spec A` for a commutative Hopf `k`-algebra `A` (every affine group scheme over `k`; we do not
  assume smooth or of finite type, which only makes the statement stronger).
  Its functor of points is `pts k A = coyoneda.obj (op A)`, i.e. `G(R) = (A ⟶ R)`; as a set
  `G(R) = A →ₐ[k] R`, with the group law given by convolution (`WithConv (A →ₐ[k] R)`, Mathlib's
  monoid structure: `(g * g') = μ ∘ (g ⊗ g') ∘ Δ`, unit `algebraMap ∘ ε`), the inverse of `g`
  being `g ∘ S` (`S` the antipode).
* A closed subscheme of `Spec A` is `V(J)(R) = {g | g(J) = 0}` for an ideal `J` of `A`
  (`zeroLocus`); a closed subgroup of `G` is a `V(J)` such that every `V(J)(R)` is a subgroup of
  `G(R)` (`IsClosedSubgroup`).
* The affine line `𝔸¹` is the forgetful functor `R ↦ R`; a function on `G` is a natural
  transformation `G ⟶ 𝔸¹` (by Yoneda these are exactly the elements of `A`).

## The answer stated

`closureDesc` is the explicit functorial description
`H̄(R) = {g ∈ G(R) | every natural φ : G ⟶ 𝔸¹ with φ_Y(i h) = 0 for all Y and all h ∈ H(Y)
satisfies φ_R(g) = 0}`,
which only involves the functors `G`, `H`, `𝔸¹`, the map `i` and natural transformations.
`main` says:
(A) for every affine group scheme `G` over a field and every monomorphism of group functors
    `i : H → G`, `closureDesc` is the smallest closed subgroup of `G` containing `H`, and it is
    also the smallest closed subscheme of `G` containing `H`;
(B) for every affine `k`-scheme `X = Spec A` and every functor `H` with a monomorphism `H → X`,
    the same formula gives the smallest closed subscheme of `X` containing `H` (so the group
    property is not needed for the description).
-/

namespace OMA.S_mo_253906

open CategoryTheory Opposite

universe u w

variable (k : Type u) [Field k]

/-- The functor of points `R ↦ Hom_k(A, R)` of the affine scheme `Spec A`. -/
abbrev pts (A : Type u) [CommRing A] [Algebra k A] : CommAlgCat.{u} k ⥤ Type u :=
  coyoneda.obj (op (CommAlgCat.of k A))

/-- The affine line `𝔸¹ : R ↦ R`. -/
abbrev affineLine : CommAlgCat.{u} k ⥤ Type u := forget (CommAlgCat.{u} k)

/-- The explicit functorial description of the closure of (the image of) `ι : H → Spec A`:
`g ∈ X(R)` lies in it iff every function `φ : Spec A ⟶ 𝔸¹` (natural transformation of functors
on `k`-algebras) vanishing on all points `ι h`, `h ∈ H(Y)`, `Y` any `k`-algebra, vanishes at `g`. -/
def closureDesc (A : Type u) [CommRing A] [Algebra k A] (Hobj : CommAlgCat.{u} k → Type w)
    (ι : ∀ S : CommAlgCat.{u} k, Hobj S → (A →ₐ[k] S)) (R : CommAlgCat.{u} k) :
    Set (A →ₐ[k] R) :=
  {g | ∀ φ : pts k A ⟶ affineLine k,
    (∀ (S : CommAlgCat.{u} k) (h : Hobj S),
      φ.app S (CommAlgCat.ofHom (ι S h)) = 0) →
    φ.app R (CommAlgCat.ofHom g) = 0}

/-- The closed subscheme `V(J)` of `Spec A`, as a subfunctor of its functor of points. -/
def zeroLocus {A : Type u} [CommRing A] [Algebra k A] (J : Ideal A) (R : CommAlgCat.{u} k) :
    Set (A →ₐ[k] R) :=
  {g | ∀ a ∈ J, g a = 0}

/-- `V(J)` is a closed subgroup of `G = Spec A`: for every `k`-algebra `R`, `V(J)(R)` contains
the unit of `G(R)` and is closed under the (convolution) product and under inversion
`g ↦ g ∘ S`. -/
def IsClosedSubgroup (A : Type u) [CommRing A] [HopfAlgebra k A] (J : Ideal A) : Prop :=
  ∀ R : CommAlgCat.{u} k,
    (1 : WithConv (A →ₐ[k] R)).ofConv ∈ zeroLocus k J R ∧
    (∀ g ∈ zeroLocus k J R, ∀ g' ∈ zeroLocus k J R,
      (WithConv.toConv g * WithConv.toConv g').ofConv ∈ zeroLocus k J R) ∧
    (∀ g ∈ zeroLocus k J R, g.comp (HopfAlgebra.antipodeAlgHom k A) ∈ zeroLocus k J R)

/-- `Hbar` is the closure of `ι : H → Spec A` as a closed subscheme: it is a closed subscheme
`V(J)`, every `ι h` lies in it, and it is contained in every closed subscheme containing all
`ι h`. -/
def IsSubschemeClosure (A : Type u) [CommRing A] [Algebra k A] (Hobj : CommAlgCat.{u} k → Type w)
    (ι : ∀ S : CommAlgCat.{u} k, Hobj S → (A →ₐ[k] S))
    (Hbar : ∀ R : CommAlgCat.{u} k, Set (A →ₐ[k] R)) : Prop :=
  (∃ J : Ideal A, ∀ R, Hbar R = zeroLocus k J R) ∧
  (∀ (S : CommAlgCat.{u} k) (h : Hobj S), ι S h ∈ Hbar S) ∧
  (∀ J' : Ideal A, (∀ (S : CommAlgCat.{u} k) (h : Hobj S), ι S h ∈ zeroLocus k J' S) →
    ∀ R, Hbar R ⊆ zeroLocus k J' R)

/-- `Hbar` is the closure of `ι : H → G` as a closed subgroup: it is a closed subgroup `V(J)` of
`G`, every `ι h` lies in it, and it is contained in every closed subgroup containing all `ι h`. -/
def IsSubgroupClosure (A : Type u) [CommRing A] [HopfAlgebra k A]
    (Hobj : CommAlgCat.{u} k → Type w)
    (ι : ∀ S : CommAlgCat.{u} k, Hobj S → (A →ₐ[k] S))
    (Hbar : ∀ R : CommAlgCat.{u} k, Set (A →ₐ[k] R)) : Prop :=
  (∃ J : Ideal A, IsClosedSubgroup k A J ∧ ∀ R, Hbar R = zeroLocus k J R) ∧
  (∀ (S : CommAlgCat.{u} k) (h : Hobj S), ι S h ∈ Hbar S) ∧
  (∀ J' : Ideal A, IsClosedSubgroup k A J' →
    (∀ (S : CommAlgCat.{u} k) (h : Hobj S), ι S h ∈ zeroLocus k J' S) →
    ∀ R, Hbar R ⊆ zeroLocus k J' R)

theorem main :
    (∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
      (H : CommAlgCat.{u} k ⥤ GrpCat.{w})
      (i : ∀ R : CommAlgCat.{u} k, H.obj R →* WithConv (A →ₐ[k] R)),
      (∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) (h : H.obj R),
        (i S ((H.map f).hom h)).ofConv = f.hom.comp (i R h).ofConv) →
      (∀ R : CommAlgCat.{u} k, Function.Injective (i R)) →
      IsSubgroupClosure k A (fun S => H.obj S) (fun S h => (i S h).ofConv)
          (closureDesc k A (fun S => H.obj S) (fun S h => (i S h).ofConv)) ∧
        IsSubschemeClosure k A (fun S => H.obj S) (fun S h => (i S h).ofConv)
          (closureDesc k A (fun S => H.obj S) (fun S h => (i S h).ofConv))) ∧
    (∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
      (H : CommAlgCat.{u} k ⥤ Type w)
      (i : ∀ R : CommAlgCat.{u} k, H.obj R → (A →ₐ[k] R)),
      (∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) (h : H.obj R),
        i S (H.map f h) = f.hom.comp (i R h)) →
      (∀ R : CommAlgCat.{u} k, Function.Injective (i R)) →
      IsSubschemeClosure k A (fun S => H.obj S) i (closureDesc k A (fun S => H.obj S) i)) := by
  sorry

end OMA.S_mo_253906

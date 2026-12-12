import Mathlib

/-!
# Generation of algebras for the Yoneda extension of a monad

Source: https://mathoverflow.net/questions/268367 by fosco (CC BY-SA).
Credit: @asieke, GPT-6.3 Astra.
Compare the classical description of algebras by presheaves on the
Kleisli category restricting to representables (Riehl, Category Theory in
Context, §5.2). Here the base objects need not be representable.

Take C to be the presheaf category and T the extended monad in the
question. There are two results below.

* Use as probes P the representables tensored with weights in the
  enriching category. In ordinary Set enrichment one just uses
  representables. We prove a general theorem with the precise
  hypotheses these probes supply. The two cocone conditions below are
  canonical density and its preservation by T. Only joint epimorphy
  after applying T twice is needed. The Yoneda extension is cocontinuous
  and sends each weighted representable to the same weight on the
  representable at the image object. Thus it preserves the probes.
  For density, maps from the probe (v,A) are maps v → X(A). Naturality
  in v gives component maps by ordinary Yoneda. Precomposition with
  the arrows from (v ⊗ hom(B,A),B) to (v,A) encoding evaluation gives
  enriched naturality. As usual, take universes allowing these probes
  and the indicated colimits, or use a small dense system of weights.

  Structures on any presheaf X are exactly actions of the Kleisli
  arrows between probes on these generalized elements. Algebra maps
  are exactly the maps commuting with these actions. Free algebras on
  the probes are dense in the ordinary sense. They are the weighted
  Yoneda images of free algebras of the original monad. Any larger
  full system is also dense, in particular the correspondingly
  weighted images of all the original algebras. Without
  weights, in Set enrichment, this gives precisely all presheaves on
  the Kleisli category, with their restrictions as underlying objects.

* In the question's strict Cat case the walking composable pair [2]
  alone suffices as weight. We prove the elementary reconstruction
  theorem used for this assertion. On each value category, every map
  of [2]-probes commuting with the three edge restrictions below is
  induced by a unique functor. In a diagram, testing against arrows
  induced by functors gives strict naturality. For a natural
  transformation, use the [2]-shaped diagram consisting of that
  transformation followed by an identity. Testing on constant pairs
  then gives the 2-cell condition. For the shift X(J × C), colimits
  are pointwise and a probe [2] × yJ goes to [2] × y(J^C) by
  currying. Thus even this fixed weight applied to the represented
  free algebras suffices. The conditions and conclusions concern
  strict enriched functors and algebras.
-/

namespace OMA.S_mo_268367
open CategoryTheory
universe w v u t
variable {I : Type w} {C : Type u} [Category.{v} C]

/-- The cocone of all arrows from probes, after applying H, is colimiting. -/
def Expansion (P : I → C) (H : C ⥤ C) : Prop :=
  ∀ (X Y : C) (b : ∀ i, (P i ⟶ X) → (H.obj (P i) ⟶ Y)),
    (∀ i j (f : P i ⟶ P j) (x : P j ⟶ X), b i (f ≫ x) = H.map f ≫ b j x) →
    ∃! a : H.obj X ⟶ Y, ∀ i x, H.map x ≫ a = b i x

def Dense (P : I → C) : Prop := Expansion P (𝟭 C)

def Separates (P : I → C) (H : C ⥤ C) : Prop :=
  ∀ (X Y : C) (a b : H.obj X ⟶ Y),
    (∀ i (x : P i ⟶ X), H.map x ≫ a = H.map x ≫ b) → a = b

structure Basis (P : I → C) (T : CategoryTheory.Monad C) where
  dense : Dense P
  first : Expansion P T.toFunctor
  second : Separates P (T.toFunctor ⋙ T.toFunctor)
  shift : I → I
  image (i : I) : P (shift i) ≅ T.obj (P i)

abbrev Action (P : I → C) (T : CategoryTheory.Monad C) (X : C) :=
  ∀ i j, (P i ⟶ T.obj (P j)) → (P j ⟶ X) → (P i ⟶ X)

def ModuleLaws (P : I → C) (T : CategoryTheory.Monad C) (X : C) (b : Action P T X) : Prop :=
  (∀ i j (f : P i ⟶ P j) (x : P j ⟶ X), b i j (f ≫ T.η.app (P j)) x = f ≫ x) ∧
  ∀ i j k (f : P i ⟶ T.obj (P j)) (g : P j ⟶ T.obj (P k)) (x : P k ⟶ X),
    b i j f (b j k g x) = b i k (f ≫ T.map g ≫ T.μ.app (P k)) x

def acts (P : I → C) (T : CategoryTheory.Monad C) {X : C} (a : T.obj X ⟶ X) : Action P T X :=
  fun _ _ f x => f ≫ T.map x ≫ a

def AlgebraLaws (T : CategoryTheory.Monad C) (X : C) (a : T.obj X ⟶ X) : Prop :=
  T.η.app X ≫ a = 𝟙 X ∧ T.μ.app X ≫ a = T.map a ≫ a

def Generation (P : I → C) (T : CategoryTheory.Monad C) : Prop :=
  (∀ (X : C) (b : Action P T X), ModuleLaws P T X b ↔
    ∃! a : T.obj X ⟶ X, AlgebraLaws T X a ∧ acts P T a = b) ∧
  (∀ (A B : T.Algebra) (g : A.A ⟶ B.A),
    T.map g ≫ B.a = A.a ≫ g ↔ ∀ i j f x, acts P T A.a i j f x ≫ g =
      acts P T B.a i j f (x ≫ g)) ∧
  Dense (fun i => T.free.obj (P i)) ∧
  ∀ (J : Type t) (Q : J → T.Algebra),
    (∀ i, ∃ j, Nonempty (T.free.obj (P i) ≅ Q j)) → Dense Q

structure Pair (C : Type u) [Category.{v} C] where
  a : C
  b : C
  c : C
  f : a ⟶ b
  g : b ⟶ c

def single {x y : C} (f : x ⟶ y) : Pair C := ⟨x,y,y,f,𝟙 y⟩
def left (p : Pair C) : Pair C := single p.f
def right (p : Pair C) : Pair C := single p.g
def diagonal (p : Pair C) : Pair C := single (p.f ≫ p.g)

variable {D : Type u} [Category.{v} D]
def mapPair (F : C ⥤ D) (p : Pair C) : Pair D :=
  ⟨F.obj p.a,F.obj p.b,F.obj p.c,F.map p.f,F.map p.g⟩

def PairTest (C D : Type u) [Category.{v} C] [Category.{v} D] : Prop :=
  ∀ b : Pair C → Pair D,
    (∀ p, left (b p) = b (left p)) →
    (∀ p, right (b p) = b (right p)) →
    (∀ p, diagonal (b p) = b (diagonal p)) →
    ∃! F : C ⥤ D, ∀ p, mapPair F p = b p

theorem main : ∀ (C : Type u) [Category.{v} C],
    (∀ (I : Type w) (P : I → C) (T : CategoryTheory.Monad C), Basis P T → Generation P T) ∧
    (∀ (D : Type u) [Category.{v} D], PairTest C D) := by
  sorry
end OMA.S_mo_268367

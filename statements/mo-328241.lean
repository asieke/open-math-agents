import Mathlib

/-!
# Two tests for generation of an enriched multicategory

Source: https://mathoverflow.net/questions/328241 by FKranhold (CC BY-SA).
Credit: @asieke, GPT-6.3 Astra.

I indexes profiles, C is the enriching category, O i is the object of
operations. Take as seeds the generating arrows and identities, as unary
operations the relabellings, and as binary operations all legal one-slot
insertions. For categories take pairs as profiles and ordinary composition
as insertion. For a nonsymmetric multicategory take no relabellings.

A tree evaluation is decomposed into binary grafts, starting with corollas
and the trivial edge. Each insertion joins two trees and conversely one
can cut an internal edge of any nontrivial tree and continue by induction.
Different choices of order, brackets, automorphisms and inserted identities
do not matter for joint epimorphy, since the evaluation maps agree up to
precomposition by isomorphisms by the operad axioms. Thus we work with all
expressions and need no coherence assumptions in the theorem. The predicate
Eval forgets repetitions. The coproduct map of the question is epic exactly
when the summands are jointly epic, by the coproduct universal property.

The first equivalent test uses only closed systems of sieves, with no
hypotheses on images or tensor. The second uses ordinary submulticategories.
For its converse assume image covers for the evaluation families that
remain strong covers in pairs under tensor. This holds, for example, in
sets and graded modules by taking the subobject spanned by all evaluations.
More generally take strong epi/mono images of the coproduct maps when
tensor preserves coproducts and strong epis separately. The lifting property
for pairs follows by lifting the tensor of the two image covers, after
assembling lifts out of each pair of summands by the coproduct property.

The conclusion of the second test must allow proper epic subobjects.
In commutative rings with coproduct tensor over the integers, take the
one-object category with endomorphisms ℚ and seed the unit ℤ → ℚ.
Multiplication restricts to the submonoid ℤ. Already the seed is epic,
although this submonoid is proper. We include the underlying ring facts.
-/

open CategoryTheory
universe v u w
namespace OMA.S_mo_328241

structure System (I : Type w) (C : Type u) [Category.{v} C] where
  O : I → C
  ten : C → C → C
  map {A B D E : C} : (A ⟶ B) → (D ⟶ E) → (ten A D ⟶ ten B E)
  comp {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (h : E ⟶ F) (k : F ⟶ G) :
    map (f ≫ g) (h ≫ k) = map f h ≫ map g k
  seed (i : I) (X : C) : (X ⟶ O i) → Prop
  unary (i j : I) : (O i ⟶ O j) → Prop
  graft (i j k : I) : (ten (O i) (O j) ⟶ O k) → Prop

variable {I : Type w} {C : Type u} [Category.{v} C] (D : System I C)

abbrev Family (B : I → C) := ∀ i (X : C), (X ⟶ B i) → Prop

inductive Eval : Family D.O
  | start {i X f} : D.seed i X f → Eval i X f
  | step {i j X f a} : D.unary i j a → Eval i X f → Eval j X (f ≫ a)
  | join {i j k X Y f g a} : D.graft i j k a → Eval i X f → Eval j Y g →
      Eval k (D.ten X Y) (D.map f g ≫ a)

def Joint (B : I → C) (H : Family B) : Prop :=
  ∀ i (Z : C) (p q : B i ⟶ Z), (∀ X f, H i X f → f ≫ p = f ≫ q) → p = q

structure Closed (S : Family D.O) : Prop where
  seed : ∀ i X f, D.seed i X f → S i X f
  sieve : ∀ i X Y f (a : Y ⟶ X), S i X f → S i Y (a ≫ f)
  step : ∀ i j X f a, D.unary i j a → S i X f → S j X (f ≫ a)
  join : ∀ i j k X Y f g a, D.graft i j k a → S i X f → S j Y g →
    S k (D.ten X Y) (D.map f g ≫ a)

def SieveTest := ∀ S, Closed D S → Joint D.O S

structure Sub (B : I → C) (m : ∀ i, B i ⟶ D.O i) : Prop where
  seed : ∀ i X f, D.seed i X f → ∃ z : X ⟶ B i, z ≫ m i = f
  step : ∀ i j a, D.unary i j a → ∃ z : B i ⟶ B j, z ≫ m j = m i ≫ a
  join : ∀ i j k a, D.graft i j k a →
    ∃ z : D.ten (B i) (B j) ⟶ B k, z ≫ m k = D.map (m i) (m j) ≫ a

def SubTest := ∀ (B : I → C) (m : ∀ i, B i ⟶ D.O i), (∀ i, Mono (m i)) →
  Sub D B m → ∀ i, Epi (m i)

structure Images (B : I → C) (m : ∀ i, B i ⟶ D.O i) (H : Family B) : Prop where
  mono : ∀ i, Mono (m i)
  factor : ∀ i X f, Eval D i X f → ∃ z : X ⟶ B i, z ≫ m i = f
  above : ∀ i X f, H i X f → Eval D i X (f ≫ m i)
  cover : Joint B H
  lift : ∀ i (Y Z : C) (n : Y ⟶ Z), Mono n → ∀ u : B i ⟶ Z,
    (∀ X f, H i X f → ∃ z : X ⟶ Y, z ≫ n = f ≫ u) → ∃ t : B i ⟶ Y, t ≫ n = u
  pair : ∀ i j (Y Z : C) (n : Y ⟶ Z), Mono n → ∀ u : D.ten (B i) (B j) ⟶ Z,
    (∀ X W f g, H i X f → H j W g → ∃ z : D.ten X W ⟶ Y, z ≫ n = D.map f g ≫ u) →
      ∃ t : D.ten (B i) (B j) ⟶ Y, t ≫ n = u

def HasImages := ∃ B m H, Images D B m H

/-- An evaluation map from a chosen sum of tree tensors. Only joint
epimorphy of the injections is needed, so the sum may be any quotient
respecting evaluation. The last field permits coherence isomorphisms and
using a single representative of each tree. -/
structure Presentation (T : I → C) (e : ∀ i, T i ⟶ D.O i) (L : Family T) : Prop where
  joint : Joint T L
  leg : ∀ i X f, L i X f → Eval D i X (f ≫ e i)
  repr : ∀ i X f, Eval D i X f → ∃ (Y : C) (g : Y ⟶ T i) (a : X ⟶ Y),
    L i Y g ∧ a ≫ g ≫ e i = f

/-- The image is the least closed subobject containing the seeds. -/
def Least (B : I → C) (m : ∀ i, B i ⟶ D.O i) :=
  Sub D B m ∧ ∀ (A : I → C) (n : ∀ i, A i ⟶ D.O i), (∀ i, Mono (n i)) →
    Sub D A n → ∀ i, ∃! u : B i ⟶ A i, u ≫ n i = m i

theorem main :
    (∀ (I : Type w) (C : Type u) [Category.{v} C] (D : System I C),
      (∀ T e L, Presentation D T e L → ((∀ i, Epi (e i)) ↔ Joint D.O (Eval D))) ∧
      (∀ B m H, Images D B m H → Least D B m) ∧
      (Joint D.O (Eval D) ↔ SieveTest D) ∧
      (Joint D.O (Eval D) → SubTest D) ∧
      (HasImages D → (Joint D.O (Eval D) ↔ SubTest D))) ∧
    (∀ (R : Type) [CommRing R] (f g : ℚ →+* R),
      f.comp (Int.castRingHom ℚ) = g.comp (Int.castRingHom ℚ) → f = g) ∧
    ¬ Function.Surjective (Int.castRingHom ℚ) := by
  sorry

end OMA.S_mo_328241

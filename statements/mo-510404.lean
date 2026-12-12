import Mathlib

/-!
# Structure of weighted colimits

Source: https://mathoverflow.net/questions/510404 (Lorenzo Riva, CC BY-SA).
Formalization by @asieke with GPT-6.3 Astra.

The answer is yes. In fact L is an equivalence. Only the Kan hypothesis
on Fg is needed. Work in homotopy categories of the *coherent diagram*
categories, never diagrams in homotopy categories. In particular
h Fun(B,T) means π₀ of mapping spaces AFTER taking the functor category.
This handles arbitrary ∞-categories in the question. There are no
strictification or discreteness assumptions.

We state the argument in universal-property form, spelling out the
data needed from the ∞-categorical calculus below. In particular this is
a formal implication between universal properties, not a construction
of a model of ∞-categories in Lean.

Use C = h Cat∞, B = h Fun(ℬ,Cat∞), A = h Fun(𝒜,Cat∞), R restriction along h,
X = Fg. For a test category T, let D be b ↦ Fun(W(gb), T), with W(gb)
viewed as an ∞-groupoid. Mapping out of the weighted colimit amounts
to giving a coherent transformation X → D. We explicitly implement
this transposition by the end formula. In h Fun(Tw(ℬ),Spaces) the
diagrams whose limits compute the two transformation spaces have values

  Map(W(gb'), Map(Xb,T))     and     Map(Xb, Fun(W(gb'),T))

at b → b'. They are naturally equivalent by the cotensor adjunction.
The equivalence restricts along Tw(h). The end is maps out of the terminal
diagram. These facts are expressed by Ends and Restrict below, which
only use homotopy classes. This is enough to detect the equivalence L.
The same proof works with other cotensored targets.

For the conclusion take presheaves of spaces on the two colimits and
use the pointwise formula with weight Map(L-,y). By Yoneda, the cone
at y is restriction of maps from the representable at y. We prove the
universal property even with arbitrary weights and arbitrary presheaves.
-/

namespace OMA.S_mo_510404
open CategoryTheory

universe a b c d e p q r s w

/-- E is the homotopy category of diagrams of spaces on the twisted
arrow category. W is the diagram for weighted cocones, V for maps
to the cotensor. One denotes the terminal diagram in this application.
No preservation of a limit by restriction is assumed. -/
structure Ends (E : Type e) [Category.{w} E] (M : Type r) where
  one : E
  W : E
  V : E
  transpose : W ≅ V
  read : (one ⟶ V) ≃ M

namespace Ends

variable {E : Type e} [Category.{w} E] {M : Type r}

abbrev Cone (D : Ends E M) := D.one ⟶ D.W

/-- Restriction of diagrams and the identifications of their restrictions.
The two equations are just naturality of currying and of the end formula.
ρ is the map on *ordinary coherent* transformations, not on weighted cones. -/
structure Restrict {E' : Type d} [Category.{s} E'] {M' : Type q}
    (D : Ends E M) (D' : Ends E' M') (ρ : M → M') where
  U : E ⥤ E'
  unit : D'.one ≅ U.obj D.one
  weight : U.obj D.W ≅ D'.W
  power : U.obj D.V ≅ D'.V
  square : weight.hom ≫ D'.transpose.hom = U.map D.transpose.hom ≫ power.hom
  read_map (g : D.one ⟶ D.V) : D'.read (unit.hom ≫ U.map g ≫ power.hom) = ρ (D.read g)

def restrict {E' : Type d} [Category.{s} E'] {M' : Type q}
    {D : Ends E M} {D' : Ends E' M'} {ρ : M → M'}
    (u : Restrict D D' ρ) (f : D.Cone) : D'.Cone :=
  u.unit.hom ≫ u.U.map f ≫ u.weight.hom

end Ends

section
variable {A : Type a} {B : Type b} {C : Type c}
  [Category.{p} A] [Category.{q} B] [Category.{r} C]
  {E : Type e} {E' : Type d} [Category.{w} E] [Category.{s} E']

/-- We use just the π₀ part of the left Kan extension hypothesis.
The universal cell is the identity since the small functor is the restriction. -/
def LeftExtension (R : B ⥤ A) (X : B) : Prop :=
  ∀ D : B, Function.Bijective (fun f : X ⟶ D => R.map f)

/-- The two weighted colimit universal properties and the defining equation
of the canonical L, tested on every outgoing functor into every T. In
particular neither bijectivity of restriction of weighted cocones nor
any property of L beyond being the comparison is assumed. -/
structure Comparison (R : B ⥤ A) (X : B) (E : Type e) (E' : Type d)
    [Category.{w} E] [Category.{s} E'] {U V : C} (L : U ⟶ V) where
  cotensor (T : C) : B
  big (T : C) : Ends E (X ⟶ cotensor T)
  small (T : C) : Ends E' (R.obj X ⟶ R.obj (cotensor T))
  change (T : C) : Ends.Restrict (big T) (small T) (fun f => R.map f)
  bigUP (T : C) : (V ⟶ T) ≃ (big T).Cone
  smallUP (T : C) : (U ⟶ T) ≃ (small T).Cone
  inclusions (T : C) (f : V ⟶ T) :
    smallUP T (L ≫ f) = Ends.restrict (change T) (bigUP T f)

/-- In the application P Y = h Fun(Yᵒᵖ, Spaces). As h Cat∞ has
isomorphism classes of functors as arrows, choose representatives.
Identity and composition have comparison isomorphisms. No coherence
choices are needed, and in particular the action need not be strict. -/
structure Presheaves (C : Type c) [Category.{r} C] where
  P : C → Cat.{a,a}
  res {Y Z : C} : (Y ⟶ Z) → (P Z ⥤ P Y)
  identity (Y : C) : Nonempty (res (𝟙 Y) ≅ 𝟭 (P Y))
  comp {Y Z T : C} (f : Y ⟶ Z) (g : Z ⟶ T) :
    Nonempty (res (f ≫ g) ≅ res g ⋙ res f)


/-- At y in V use W = Map(-,y), H = Map(K-,t), and
D = π₀ Map(Ky,t). The Yoneda map sends a morphism to postcomposition.
The map to the restricted cone is precisely the comparison for Lan
at y. Quantifying over every H includes all K, all targets and all t.
A natural map of spaces is detected by the same tests for all t,
including cotensors by spaces. -/
def Pointwise (S : Presheaves C) {U V : C} (L : U ⟶ V) : Prop :=
  ∀ (W H : S.P V) (D : Type q) (yon : D ≃ (W ⟶ H)),
    Function.Bijective (fun f : D => (S.res L).map (yon f))

theorem main :
    ∀ {A : Type a} {B : Type b} {C : Type c}
      [Category.{p} A] [Category.{q} B] [Category.{r} C]
      (E : Type e) (E' : Type d) [Category.{w} E] [Category.{s} E']
      (R : B ⥤ A) (X : B) {U V : C} (L : U ⟶ V),
      LeftExtension R X → Comparison R X E E' L →
        IsIso L ∧ ∀ S : Presheaves C, Pointwise S L := by
  sorry

end
end OMA.S_mo_510404

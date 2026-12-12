import OMAStatements.S_mo_127476
import Mathlib

/-!
# One exterior construction by a colimit of tensor words

Question by Martin Brandenburg (CC BY-SA), https://mathoverflow.net/questions/127476
Statement and proposed sign and absorbing-scalar relations by @Eloitor.
Proof by @asieke with GPT-6.3 Astra.

The two examples have very different notions of diagonals. We avoid
choosing a diagonal in the ambient category. Keep the exchange law on
the whole tensor square and test the second law on points from the unit,
as in the formal question. We recover the total monoid in each example.
Union can drop degree, so this does not claim a graded multiplication.

## Constructing the object

Take binary trees in one letter and a unit. A term consists of two
trees and a map from the tensor word of the first tree to that of
the second. It is evaluated in any admissible model by following that
map by multiplication in the model. Take as arrows those maps between
the source words preserving this evaluation in every model.

The quantifier over models only occurs in a proposition. Both objects
and arrows of this index category are small. Take the colimit of the
source words. Two evaluations along maps out of the same word agree
in the colimit whenever they agree in every model. Indeed, a term
representing their common value maps into both terms. This is why we
keep arbitrary changes of source in the diagram.

## Proving the laws

Grafting trees gives multiplication. It descends by preservation of
colimits in each variable separately. Test the monoid laws on tuples
of terms and use the preceding criterion. Test the two generator
relations by the same criterion on the tensor square and the unit.
Each model already defines a cocone. Its induced map preserves the
product, and uniqueness follows by induction on words. Apply uniqueness
also to obtain functoriality and identify any other presentation.

For sets, evaluate a finite subset by multiplying the commuting
idempotents in any order. The target monoid itself need not commute.
For modules the exchange law follows by polarization, while the point
relation gives square zero even in characteristic two. The proof uses
Mathlib's universal property of ExteriorAlgebra and the monoid-object
to algebra correspondence in Mathlib.CategoryTheory.Monoidal.Internal.Module.
The conversion of a monoid map below follows the construction there
with the source ring structure fixed explicitly.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section
variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {s z : 𝟙_ C ⟶ 𝟙_ C} {X : C}

structure Model (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) where
  B : Mon C
  gen : X ⟶ B.X
  ok : GeneratorLaws s z B gen

inductive Shape
  | e
  | x
  | pair (l r : Shape)

def obj (X : C) : Shape → C
  | .e => 𝟙_ C
  | .x => X
  | .pair i j => obj X i ⊗ obj X j

def ev (A : Model s z X) : ∀ i, obj X i ⟶ A.B.X
  | .e => η[A.B.X]
  | .x => A.gen
  | .pair i j => (ev A i ⊗ₘ ev A j) ≫ μ[A.B.X]

structure Term (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) where
  dom : Shape
  out : Shape
  pre : obj X dom ⟶ obj X out

def value (a : Term s z X) (A : Model s z X) : obj X a.dom ⟶ A.B.X :=
  a.pre ≫ ev A a.out

instance : Category.{u} (Term s z X) where
  Hom a b := {p : obj X a.dom ⟶ obj X b.dom // ∀ A : Model s z X, p ≫ value b A = value a A}
  id a := ⟨𝟙 _, fun _ => by simp⟩
  comp f g := ⟨f.val ≫ g.val,fun A => by rw [Category.assoc,g.property,f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def diag (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : Term s z X ⥤ C where
  obj a := obj X a.dom
  map p := p.val
  map_id _ := rfl
  map_comp _ _ := rfl

def pureT (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) (i : Shape) : Term s z X :=
  ⟨i,i,𝟙 _⟩

def joinT (a b : Term s z X) : Term s z X :=
  ⟨.pair a.dom b.dom,.pair a.out b.out,a.pre ⊗ₘ b.pre⟩

lemma value_join (a b : Term s z X) (A : Model s z X) :
    value (joinT a b) A = (value a A ⊗ₘ value b A) ≫ μ[A.B.X] := by
  exact tensorHom_comp_tensorHom_assoc a.pre b.pre (ev A a.out) (ev A b.out) μ[A.B.X]

lemma value_pure (i : Shape) (A : Model s z X) :
    value (pureT s z X i) A = ev A i := Category.id_comp _

variable [HasColimits C]

abbrev Q (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) := colimit (diag s z X)
def inc (a : Term s z X) : obj X a.dom ⟶ Q s z X := colimit.ι (diag s z X) a
def liftTo (A : Model s z X) : Q s z X ⟶ A.B.X :=
  colimit.desc (diag s z X) {
    pt := A.B.X
    «ι» := {
      app := fun a => value a A
      naturality := fun _ _ p => by
        exact (p.property A).trans (Category.comp_id _).symm
    }}

lemma inc_lift (a : Term s z X) (A : Model s z X) :
    inc a ≫ liftTo A = value a A := by unfold inc liftTo; erw [colimit.ι_desc]

lemma relate (a b : Term s z X) (f : obj X a.dom ⟶ obj X b.dom)
    (h : ∀ A : Model s z X, f ≫ value b A = value a A) :
    f ≫ inc b = inc a := colimit.w (diag s z X) (show a ⟶ b from ⟨f,h⟩)

lemma compareT {i : Shape} (a b : Term s z X)
    (f : obj X i ⟶ obj X a.dom) (g : obj X i ⟶ obj X b.dom)
    (h : ∀ A, f ≫ value a A = g ≫ value b A) :
    f ≫ inc a = g ≫ inc b := by
  let c : Term s z X := ⟨i,a.out,f ≫ a.pre⟩
  have hc (A) : value c A = f ≫ value a A := Category.assoc _ _ _
  exact (relate c a f (fun A => (hc A).symm)).trans
    (relate c b g (fun A => ((hc A).trans (h A)).symm)).symm

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section
variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {s z : 𝟙_ C ⟶ 𝟙_ C} {X : C}
  [HasColimits C] [∀ Y : C, PreservesColimits (tensorLeft Y)]
  [∀ Y : C, PreservesColimits (tensorRight Y)]

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma descend (F : C ⥤ C) [PreservesColimits F] {Y : C}
    (g : ∀ a : Term s z X, F.obj (obj X a.dom) ⟶ Y)
    (h : ∀ (a b : Term s z X) (p : a ⟶ b), F.map p.val ≫ g b = g a) :
    ∃ u : F.obj (Q s z X) ⟶ Y, ∀ a, F.map (inc a) ≫ u = g a := by
  let c : Cocone (diag s z X ⋙ F) := {
    pt := Y
    «ι» := {
      app := g
      naturality := fun a b p => (h a b p).trans (Category.comp_id _).symm }}
  let ht := isColimitOfPreserves F (colimit.isColimit (diag s z X))
  exact ⟨ht.desc c, fun i => ht.fac c i⟩

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma qext {Y : C} (f g : Q s z X ⟶ Y) (h : ∀ a, inc a ≫ f = inc a ≫ g) : f = g :=
  colimit.hom_ext (fun j => h j)

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma fext (F : C ⥤ C) [PreservesColimits F] {Y : C} (f g : F.obj (Q s z X) ⟶ Y)
    (h : ∀ a, F.map (inc a) ≫ f = F.map (inc a) ≫ g) : f = g :=
  (isColimitOfPreserves F (colimit.isColimit (diag s z X))).hom_ext (fun j => h j)

omit [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma left_ext (U : C) {Y : C} (f g : U ⊗ Q s z X ⟶ Y)
    (h : ∀ a, U ◁ inc a ≫ f = U ◁ inc a ≫ g) : f = g :=
  fext (tensorLeft U) f g h

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] in
lemma right_ext (U : C) {Y : C} (f g : Q s z X ⊗ U ⟶ Y)
    (h : ∀ a, inc a ▷ U ≫ f = inc a ▷ U ≫ g) : f = g :=
  fext (tensorRight U) f g h

lemma pair_ext {Y : C} (f g : Q s z X ⊗ Q s z X ⟶ Y)
    (h : ∀ a b, (inc a ⊗ₘ inc b) ≫ f = (inc a ⊗ₘ inc b) ≫ g) : f = g := by
  apply right_ext
  intro a
  apply left_ext
  intro b
  simpa only [MonoidalCategory.tensorHom_def',Category.assoc] using h a b

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma join_left (a a' b : Term s z X) (p : a ⟶ a') :
    p.val ▷ obj X b.dom ≫ inc (joinT a' b) = inc (joinT a b) := by
  refine relate (joinT a b) (joinT a' b) (p.val ▷ obj X b.dom) ?_
  intro A
  rw [value_join,value_join]
  have he := tensorHom_comp_tensorHom_assoc p.val (𝟙 (obj X b.dom))
    (value a' A) (value b A) μ[A.B.X]
  rw [tensorHom_id,Category.id_comp,p.property] at he
  exact he

omit [∀ Y : C, PreservesColimits (tensorLeft Y)] [∀ Y : C, PreservesColimits (tensorRight Y)] in
lemma join_right (a b b' : Term s z X) (p : b ⟶ b') :
    obj X a.dom ◁ p.val ≫ inc (joinT a b') = inc (joinT a b) := by
  refine relate (joinT a b) (joinT a b') (obj X a.dom ◁ p.val) ?_
  intro A
  rw [value_join,value_join]
  have he := tensorHom_comp_tensorHom_assoc (𝟙 (obj X a.dom)) p.val
    (value a A) (value b' A) μ[A.B.X]
  rw [id_tensorHom,Category.id_comp,p.property] at he
  exact he

lemma buildMul (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    ∃ u : Q s z X ⊗ Q s z X ⟶ Q s z X, ∀ a b,
      (inc a ⊗ₘ inc b) ≫ u = inc (joinT a b) := by
  have hx (a : Term s z X) : ∃ g : obj X a.dom ⊗ Q s z X ⟶ Q s z X,
      ∀ b, obj X a.dom ◁ inc b ≫ g = inc (joinT a b) :=
    descend (tensorLeft (obj X a.dom)) (fun b => inc (joinT a b)) (join_right a)
  choose g hg using hx
  have hn (a b : Term s z X) (p : a ⟶ b) : p.val ▷ Q s z X ≫ g b = g a := by
    apply left_ext
    intro c
    rw [whisker_exchange_assoc,hg,hg]
    exact join_left a b c p
  obtain ⟨u,hu⟩ := descend (tensorRight (Q s z X)) g hn
  refine ⟨u,fun a b => ?_⟩
  have e : inc a ▷ Q s z X ≫ u = g a := hu a
  rw [MonoidalCategory.tensorHom_def',Category.assoc,e,hg]

def product (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) := (buildMul s z X).choose
lemma mult (a b : Term s z X) :
    (inc a ⊗ₘ inc b) ≫ product s z X = inc (joinT a b) :=
  (buildMul s z X).choose_spec a b

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section
variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {s z : 𝟙_ C ⟶ 𝟙_ C} {X : C}

omit [SymmetricCategory C] in
lemma assocL {U V W Y : C} (f : U ⟶ Y) (g : V ⟶ Y) (h : W ⟶ Y) (m : Y ⊗ Y ⟶ Y) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ m ▷ Y ≫ m = (((f ⊗ₘ g) ≫ m) ⊗ₘ h) ≫ m := by
  simpa only [tensorHom_id,Category.comp_id] using
    tensorHom_comp_tensorHom_assoc (f ⊗ₘ g) h m (𝟙 Y) m

omit [SymmetricCategory C] in
lemma assocR {U V W Y : C} (f : U ⟶ Y) (g : V ⟶ Y) (h : W ⟶ Y) (m : Y ⊗ Y ⟶ Y) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ Y Y Y).hom ≫ Y ◁ m ≫ m =
    (α_ U V W).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ m)) ≫ m := by
  rw [associator_naturality_assoc]
  congr 1
  simpa only [id_tensorHom,Category.comp_id] using
    tensorHom_comp_tensorHom_assoc f (g ⊗ₘ h) (𝟙 Y) m m

variable [HasColimits C] [∀ Y : C, PreservesColimits (tensorLeft Y)]
  [∀ Y : C, PreservesColimits (tensorRight Y)]

lemma triple_ext {Y : C} (f g : (Q s z X ⊗ Q s z X) ⊗ Q s z X ⟶ Y)
    (h : ∀ a b c, ((inc a ⊗ₘ inc b) ⊗ₘ inc c) ≫ f = ((inc a ⊗ₘ inc b) ⊗ₘ inc c) ≫ g) :
    f = g := by
  apply left_ext
  intro c
  refine fext (tensorRight (Q s z X) ⋙ tensorRight (obj X c.dom)) _ _ ?_
  intro a
  change (inc a ▷ Q s z X) ▷ obj X c.dom ≫ _ = (inc a ▷ Q s z X) ▷ obj X c.dom ≫ _
  refine fext (tensorLeft (obj X a.dom) ⋙ tensorRight (obj X c.dom)) _ _ ?_
  intro b
  have e := h a b c
  rw [MonoidalCategory.tensorHom_def (inc a ⊗ₘ inc b) (inc c),
    MonoidalCategory.tensorHom_def' (inc a) (inc b),comp_whiskerRight] at e
  simp only [Category.assoc] at e
  exact e

def unitMap (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : 𝟙_ C ⟶ Q s z X := inc (pureT s z X .e)
def genMap (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ Q s z X := inc (pureT s z X .x)

lemma leftUnit (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitMap s z X ▷ Q s z X ≫ product s z X = (λ_ (Q s z X)).hom := by
  apply left_ext
  intro a
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def',leftUnitor_naturality]
  refine (mult (pureT s z X .e) a).trans (relate (joinT (pureT s z X .e) a) a (λ_ (obj X a.dom)).hom ?_).symm
  intro A
  rw [value_join,value_pure]
  exact (MonObj.one_mul_hom _).symm

lemma rightUnit (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    Q s z X ◁ unitMap s z X ≫ product s z X = (ρ_ (Q s z X)).hom := by
  apply right_ext
  intro a
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def,rightUnitor_naturality]
  refine (mult a (pureT s z X .e)).trans (relate (joinT a (pureT s z X .e)) a (ρ_ (obj X a.dom)).hom ?_).symm
  intro A
  rw [value_join,value_pure]
  exact (MonObj.mul_one_hom _).symm

lemma assoc (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    product s z X ▷ Q s z X ≫ product s z X =
    (α_ (Q s z X) (Q s z X) (Q s z X)).hom ≫ Q s z X ◁ product s z X ≫ product s z X := by
  apply triple_ext
  intro a b c
  rw [assocL,assocR,mult,mult]
  refine (mult (joinT a b) c).trans ?_
  erw [mult a (joinT b c)]
  symm
  refine relate (joinT (joinT a b) c) (joinT a (joinT b c))
    (α_ (obj X a.dom) (obj X b.dom) (obj X c.dom)).hom ?_
  intro A
  rw [value_join,value_join,value_join,value_join]
  exact (assocR (value a A) (value b A) (value c A) μ[A.B.X]).symm.trans
    ((congrArg (fun p => ((value a A ⊗ₘ value b A) ⊗ₘ value c A) ≫ p)
      (MonObj.mul_assoc A.B.X).symm).trans (assocL _ _ _ _))

def free (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : Mon C where
  X := Q s z X
  mon := {
    one := unitMap s z X
    mul := product s z X
    one_mul := leftUnit s z X
    mul_one := rightUnit s z X
    mul_assoc := assoc s z X }

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section
variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {s z : 𝟙_ C ⟶ 𝟙_ C} {X : C}

omit [SymmetricCategory C] in
lemma scale_nat {U V : C} (s : 𝟙_ C ⟶ 𝟙_ C) (f : U ⟶ V) :
    f ≫ (λ_ V).inv ≫ (s ▷ V) ≫ (λ_ V).hom =
      (λ_ U).inv ≫ (s ▷ U) ≫ (λ_ U).hom ≫ f := by
  erw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,leftUnitor_naturality]

lemma precomp {Y : C} (p : X ⟶ Y) {B : Mon C} {i : Y ⟶ B.X}
    (h : GeneratorLaws s z B i) : GeneratorLaws s z B (p ≫ i) := by
  obtain ⟨e,h⟩ := h
  constructor
  · erw [← tensorHom_comp_tensorHom_assoc,← BraidedCategory.braiding_naturality_assoc,
      e]
    simp only [Category.assoc]
  · intro x
    simpa only [← tensorHom_comp_tensorHom_assoc,Category.assoc] using h (x ≫ p)

variable [HasColimits C] [∀ Y : C, PreservesColimits (tensorLeft Y)]
  [∀ Y : C, PreservesColimits (tensorRight Y)]

def letters (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) := pureT s z X .x
def squareT (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) := joinT (letters s z X) (letters s z X)

lemma laws (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    GeneratorLaws s z (free s z X) (genMap s z X) := by
  let u := squareT s z X
  let p := letters s z X
  have he (A : Model s z X) : value u A = (A.gen ⊗ₘ A.gen) ≫ μ[A.B.X] := by
    unfold u squareT letters
    erw [value_join,value_pure]
    rfl
  have e : (genMap s z X ⊗ₘ genMap s z X) ≫ product s z X = inc u := mult p p
  constructor
  · change (β_ X X).hom ≫ ((genMap s z X ⊗ₘ genMap s z X) ≫ product s z X) =
      ((genMap s z X ⊗ₘ genMap s z X) ≫ product s z X) ≫
        (λ_ (Q s z X)).inv ≫ (s ▷ Q s z X) ≫ (λ_ (Q s z X)).hom
    erw [e, scale_nat, ← Category.assoc, ← Category.assoc]
    refine compareT (i:=.pair .x .x) u u _ _ ?_
    intro A
    erw [he,Category.assoc,Category.assoc,← scale_nat]
    exact A.ok.1
  · intro x
    change (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ x) ≫ ((genMap s z X ⊗ₘ genMap s z X) ≫
      product s z X) = z ≫ x ≫ genMap s z X
    erw [e, ← Category.assoc (λ_ (𝟙_ C)).inv, ← Category.assoc z x]
    refine compareT (i:=.e) u p _ _ ?_
    intro A
    erw [he,Category.assoc,Category.assoc z x]
    exact A.ok.2 x |>.trans (by unfold p letters; erw [value_pure]; rfl)

def liftHom (A : Model s z X) : free s z X ⟶ A.B where
  hom := liftTo A
  isMonHom_hom := {
    one_hom := by
      change inc (pureT s z X .e) ≫ liftTo A = _
      erw [inc_lift,value_pure]
      rfl
    mul_hom := by
      change product s z X ≫ liftTo A = (liftTo A ⊗ₘ liftTo A) ≫ μ[A.B.X]
      apply pair_ext
      intro a b
      erw [← Category.assoc,mult,inc_lift,value_join,tensorHom_comp_tensorHom_assoc,inc_lift,inc_lift] }

lemma factor (A : Model s z X) : genMap s z X ≫ (liftHom A).hom = A.gen :=
  (inc_lift (pureT s z X .x) A).trans (value_pure _ _)

lemma unique (A : Model s z X) (p : free s z X ⟶ A.B)
    (h : genMap s z X ≫ p.hom = A.gen) : p = liftHom A := by
  have hv (i : Shape) : inc (pureT s z X i) ≫ p.hom = ev A i := by
    induction i with
    | e => exact IsMonHom.one_hom p.hom
    | x => exact h
    | pair a b ha hb =>
      have ee : inc (joinT (pureT s z X a) (pureT s z X b)) =
          inc (pureT s z X (.pair a b)) := by
        simp only [joinT,pureT]
        erw [id_tensorHom,whiskerLeft_id]
        rfl
      erw [← ee,← mult,Category.assoc]
      have hm : product s z X ≫ p.hom = (p.hom ⊗ₘ p.hom) ≫ μ[A.B.X] :=
        IsMonHom.mul_hom p.hom
      erw [hm,tensorHom_comp_tensorHom_assoc,ha,hb]
      rfl
  apply Mon.Hom.ext
  change p.hom = liftTo A
  refine qext p.hom (liftTo A) ?_
  intro a
  erw [inc_lift]
  have e := relate a (pureT s z X a.out) a.pre (fun B => by erw [value_pure]; rfl)
  erw [← e,Category.assoc,hv]
  rfl

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section
variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {s z : 𝟙_ C ⟶ 𝟙_ C} {X Y Z : C}

def Presents (s z : 𝟙_ C ⟶ 𝟙_ C) {X : C} (B : Mon C) (i : X ⟶ B.X) : Prop :=
  GeneratorLaws s z B i ∧ ∀ (D : Mon C) (j : X ⟶ D.X), GeneratorLaws s z D j →
    ∃! f : B ⟶ D, i ≫ f.hom = j

lemma byGenerators {B : Mon C} {i : X ⟶ B.X} (h : Presents s z B i)
    (f : B ⟶ B) (he : i ≫ f.hom = i) : f = 𝟙 B :=
  (h.2 B i h.1).unique he (Category.comp_id i)

lemma realize (E : ExteriorFunctor s z) {B : Mon C} {i : X ⟶ B.X}
    (h : Presents s z B i) : Realizes E B i := by
  have e : Presents s z (E.F.obj X) (E.gen.app X) := ⟨E.relations X,E.universal X⟩
  obtain ⟨f,hf,_⟩ := e.2 B i h.1
  obtain ⟨g,hg,_⟩ := h.2 _ _ e.1
  have fg : f ≫ g = 𝟙 _ := by
    apply byGenerators e
    change E.gen.app X ≫ f.hom ≫ g.hom = _
    erw [← Category.assoc,hf,hg]
  have gf : g ≫ f = 𝟙 _ := by
    apply byGenerators h
    change i ≫ g.hom ≫ f.hom = _
    erw [← Category.assoc,hg,hf]
  exact ⟨⟨f,g,fg,gf⟩,hf⟩

variable [HasColimits C] [∀ Y : C, PreservesColimits (tensorLeft Y)]
  [∀ Y : C, PreservesColimits (tensorRight Y)]

lemma presents (s z : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    Presents s z (free s z X) (genMap s z X) := by
  refine ⟨laws _ _ _, fun D j hj => ?_⟩
  let A : Model s z X := ⟨D,j,hj⟩
  exact ⟨liftHom A,factor A,unique A⟩

def induced (s z : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) : free s z X ⟶ free s z Y :=
  liftHom (⟨free s z Y, f ≫ genMap s z Y, precomp f (laws s z Y)⟩ : Model s z X)

lemma induced_eq (s z : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) :
    genMap s z X ≫ (induced s z f).hom = f ≫ genMap s z Y :=
  factor (⟨free s z Y, f ≫ genMap s z Y, precomp f (laws s z Y)⟩ : Model s z X)

def functor (s z : 𝟙_ C ⟶ 𝟙_ C) : C ⥤ Mon C where
  obj X := free s z X
  map f := induced s z f
  map_id X := by
    apply byGenerators (presents s z X)
    erw [induced_eq,Category.id_comp]
  map_comp {X Y Z} f g := by
    symm
    apply unique (⟨free s z Z, (f ≫ g) ≫ genMap s z Z, precomp (f ≫ g) (laws s z Z)⟩ : Model s z X)
    change genMap s z X ≫ (induced s z f).hom ≫ (induced s z g).hom = (f ≫ g) ≫ genMap s z Z
    erw [← Category.assoc,induced_eq s z f,Category.assoc,induced_eq s z g,Category.assoc]
    rfl

def construction (s z : 𝟙_ C ⟶ 𝟙_ C) : ExteriorFunctor s z where
  F := functor s z
  gen := {
    app := genMap s z
    naturality := fun _ _ f => (induced_eq s z f).symm }
  relations := laws s z
  universal X := (presents s z X).2

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section

lemma foldUnion {X A : Type u} [Monoid A] (j : X → A)
    (hc : ∀ x y, Commute (j x) (j y)) (hi : ∀ x, j x * j x = j x) :
    ∃ p : Finset X → A, p ∅ = 1 ∧ (∀ x, p {x} = j x) ∧ ∀ a b, p (a ∪ b) = p a * p b := by
  let p := fun s : Finset X => s.noncommProd j (fun x _ y _ _ => hc x y)
  have ins : ∀ x (s : Finset X), x ∉ s → p (insert x s) = j x * p s :=
    fun x s h => Finset.noncommProd_insert_of_notMem s x j _ h
  have step : ∀ x (s : Finset X), p (insert x s) = j x * p s := by
    intro x s
    by_cases h : x ∈ s
    · rw [Finset.insert_eq_of_mem h]
      have he : p s = j x * p (s.erase x) := by
        simpa only [Finset.insert_erase h] using ins x (s.erase x) (Finset.notMem_erase x s)
      rw [he,← mul_assoc,hi]
    exact ins x s h
  have e : p ∅ = 1 := rfl
  refine ⟨p,e,fun x => ?_,fun a b => ?_⟩
  · simpa only [Finset.insert_empty,e,mul_one] using step x ∅
  induction a using Finset.induction_on with
  | empty => rw [Finset.empty_union,e,one_mul]
  | @insert x a _ ih => rw [Finset.insert_union,step,step,ih,mul_assoc]

lemma setScalars : ScalarLaws (C := Type u) (𝟙 _) (𝟙 _) := by
  refine ⟨Category.id_comp _,fun t => ⟨?_,?_⟩⟩ <;> apply ConcreteCategory.hom_ext <;>
    intro x <;> exact @Subsingleton.elim PUnit.{u+1} _ _ _

lemma setPresents (X : Type u) :
    Presents (C := Type u) (𝟙 _) (𝟙 _) (finitePowerSet X)
      (TypeCat.ofHom (fun x : X => ({x} : Finset X))) := by
  constructor
  · constructor
    · apply ConcreteCategory.hom_ext
      intro p
      exact Finset.union_comm ({p.2} : Finset X) {p.1}
    · intro x
      apply ConcreteCategory.hom_ext
      intro t
      exact Finset.union_idempotent ({x t} : Finset X)
  intro D j hj
  have hc (x y : X) : Commute (j x) (j y) :=
    (ConcreteCategory.congr_hom (CC := fun T ↦ T) hj.1 (x,y)).symm
  have hi (x : X) : j x * j x = j x :=
    ConcreteCategory.congr_hom (CC := fun T ↦ T)
      (hj.2 (TypeCat.ofHom fun _ => x)) PUnit.unit
  obtain ⟨p,he,hs,hu⟩ := foldUnion (A := D.X) j hc hi
  let g : finitePowerSet X ⟶ D := Mon.Hom.mk' (TypeCat.ofHom p)
    (by apply ConcreteCategory.hom_ext; intro t; exact he)
    (by apply ConcreteCategory.hom_ext; intro t; exact hu t.1 t.2)
  refine ⟨g,by apply ConcreteCategory.hom_ext; exact hs,?_⟩
  intro f hf
  apply Mon.Hom.ext
  apply ConcreteCategory.hom_ext
  intro s
  change f.hom s = p s
  change Finset X at s
  induction s using Finset.induction_on with
  | empty => exact (ConcreteCategory.congr_hom (CC := fun T ↦ T)
      (IsMonHom.one_hom f.hom) PUnit.unit).trans he.symm
  | @insert x a _ ih =>
    have hx : f.hom ({x} : Finset X) = j x :=
      ConcreteCategory.congr_hom (CC := fun T ↦ T) hf x
    have hm : f.hom (({x} ∪ a) : Finset X) = f.hom ({x} : Finset X) * f.hom a :=
      ConcreteCategory.congr_hom (CC := fun T ↦ T)
        (IsMonHom.mul_hom f.hom) (({x} : Finset X),a)
    rw [← Finset.singleton_union,hu,hm,hx,hs,ih]

end
end ExteriorConstruction

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical
open OMA.S_mo_127476
namespace ExteriorConstruction
universe u v
noncomputable section

open scoped TensorProduct
open ModuleCat.MonModuleEquivalenceAlgebra
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

lemma modScalars : ScalarLaws (C := ModuleCat.{u} R) (-𝟙 _) 0 := by
  constructor
  · simp
  · intro t
    simp

lemma signNeg (A : ModuleCat.{u} R) (a : A) :
    ((λ_ A).inv ≫ ((-𝟙 (𝟙_ (ModuleCat.{u} R))) ▷ A) ≫ (λ_ A).hom) a = -a := by
  simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (-(1:R)) • a = _
  rw [neg_smul,one_smul]

lemma modPresents : Presents (C := ModuleCat.{u} R) (-𝟙 _) 0 (X := ModuleCat.of R M)
    (inverse.obj (AlgCat.of R (ExteriorAlgebra R M)))
    (ModuleCat.ofHom (ExteriorAlgebra.ι R (M := M))) := by
  constructor
  · constructor
    · apply ModuleCat.hom_ext
      refine TensorProduct.ext <| LinearMap.ext₂ fun x y => ?_
      simp only [LinearMap.compr₂ₛₗ_apply,TensorProduct.mk_apply,ModuleCat.hom_comp,
        LinearMap.comp_apply]
      change ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x =
        ((λ_ (ModuleCat.of R (ExteriorAlgebra R M))).inv ≫ ((-𝟙 _) ▷ _) ≫ (λ_ _).hom)
          (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y)
      rw [signNeg]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) y x)
    · intro x
      rw [zero_comp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact ExteriorAlgebra.ι_sq_zero (R := R) (x (1 : R))
  intro D j hj
  have hz (x : M) : j x * j x = 0 := by
    let t : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R M :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
    have ht : t (1:R) = x := one_smul R x
    have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (hj.2 t)) (1:R)
    change j (t (1:R)) * j (t (1:R)) = j (t (0:R)) at h
    rw [ht,map_zero,map_zero] at h
    exact h
  let p := ExteriorAlgebra.lift R (M := M) (A := D.X) ⟨j.hom,hz⟩
  let g : inverse.obj (AlgCat.of R (ExteriorAlgebra R M)) ⟶ D :=
    Mon.Hom.mk' (ModuleCat.ofHom p.toLinearMap)
      (ModuleCat.hom_ext <| LinearMap.ext p.commutes)
      (ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext₂ <| map_mul p)
  refine ⟨g,ModuleCat.hom_ext (ExteriorAlgebra.ι_comp_lift R j.hom hz),?_⟩
  intro f hf
  let q : ExteriorAlgebra R M →ₐ[R] D.X :=
    { f.hom.hom.toAddMonoidHom with
      toFun := f.hom
      map_one' := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsMonHom.one_hom f.hom)) (1 : R)
      map_mul' := fun x y =>
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsMonHom.mul_hom f.hom)) (x ⊗ₜ[R] y)
      commutes' := fun r =>
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsMonHom.one_hom f.hom)) r }
  have hq : q = p :=
    (ExteriorAlgebra.lift_unique R j.hom hz q).mp (ModuleCat.hom_ext_iff.mp hf)
  apply Mon.Hom.ext
  apply ModuleCat.hom_ext
  exact congrArg AlgHom.toLinearMap hq

end
end ExteriorConstruction

open ExteriorConstruction OMA.S_mo_127476

theorem OMA.solution : type_of% @OMA.S_mo_127476.main := by
  refine ⟨fun _ _ _ _ _ _ _ s z _ => construction s z, ?_, ?_⟩
  · exact ⟨setScalars,fun X => realize _ (setPresents X)⟩
  · intro R _
    exact ⟨modScalars R,fun M _ _ => realize _ (modPresents R M)⟩

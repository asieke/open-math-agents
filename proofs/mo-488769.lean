import OMAStatements.S_mo_488769

namespace OMA.P_mo_488769
open CategoryTheory CategoryTheory.Limits OMA.S_mo_488769

universe u v

theorem hom_ext {A B : Loop.{u}} (f g : A ⟶ B)
    (h : ∀ x, Hom.toFun f x = Hom.toFun g x) : f = g := by
  rcases f with ⟨f, hf1, hf2⟩
  rcases g with ⟨g, hg1, hg2⟩
  have : f = g := funext h
  subst this
  rfl

def limLoop {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := {x : ∀ j, (F.obj j).carrier //
    ∀ (j j' : J) (f : j ⟶ j'), Hom.toFun (F.map f) (x j) = x j'}
  unit := ⟨fun j => (F.obj j).unit, fun _ _ f => Hom.map_unit (F.map f)⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.1 j) (y.1 j), fun j j' f => by
    rw [Hom.map_op (F.map f), x.2, y.2]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul _)
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one _)
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv _ _)
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul _ _)
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul _ _)
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv _ _)

def limCone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cone F where
  pt := limLoop F
  π := { app := fun j => (⟨fun x => x.1 j, rfl, fun _ _ _ => rfl⟩ : Hom (limLoop F) (F.obj j))
         naturality := fun j j' f => hom_ext _ _ fun x => (x.2 j j' f).symm }

def limIsLimit {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : IsLimit (limCone F) where
  lift s := (⟨fun x => ⟨fun j => Hom.toFun (s.π.app j) x, fun j j' f => by
      have h := congrArg (fun g => Hom.toFun g x) (s.π.naturality f)
      exact h.symm⟩,
    Subtype.ext (funext fun j => Hom.map_unit (s.π.app j)),
    fun o x y => Subtype.ext (funext fun j => Hom.map_op (s.π.app j) o x y)⟩ : Hom s.pt (limLoop F))
  fac s j := hom_ext _ _ fun x => rfl
  uniq s m hm := hom_ext _ _ fun x => Subtype.ext (funext fun j =>
    congrArg (fun g => Hom.toFun g x) (hm j))

inductive LTerm (X : Type u) : Type u
  | leaf : X → LTerm X
  | unit : LTerm X
  | op : Op → LTerm X → LTerm X → LTerm X

def LTerm.eval {X : Type u} (L : Loop.{u}) (v : X → L.carrier) : LTerm X → L.carrier
  | .leaf x => v x
  | .unit => L.unit
  | .op o a b => L.op o (LTerm.eval L v a) (LTerm.eval L v b)

def cval {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}} (c : Cocone F) :
    LTerm (Σ j, (F.obj j).carrier) → c.pt.carrier :=
  LTerm.eval c.pt (fun p => Hom.toFun (c.ι.app p.1) p.2)

def colimSetoid {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    Setoid (LTerm (Σ j, (F.obj j).carrier)) where
  r a b := ∀ c : Cocone F, cval c a = cval c b
  iseqv := ⟨fun _ _ => rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

def colimLoop {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := Quotient (colimSetoid F)
  unit := Quotient.mk _ .unit
  op o := Quotient.map₂ (LTerm.op o) (fun a a' ha b b' hb c => by
    show c.pt.op o (cval c a) (cval c b) = c.pt.op o (cval c a') (cval c b')
    rw [ha c, hb c])
  one_mul x := Quotient.inductionOn x fun a =>
    Quotient.sound (a := LTerm.op .mul .unit a) fun c => c.pt.one_mul _
  mul_one x := Quotient.inductionOn x fun a =>
    Quotient.sound (a := LTerm.op .mul a .unit) fun c => c.pt.mul_one _
  mul_ldiv x y := Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (a := LTerm.op .mul a (LTerm.op .ldiv a b)) fun c => c.pt.mul_ldiv _ _
  ldiv_mul x y := Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (a := LTerm.op .ldiv a (LTerm.op .mul a b)) fun c => c.pt.ldiv_mul _ _
  rdiv_mul x y := Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (a := LTerm.op .mul (LTerm.op .rdiv a b) b) fun c => c.pt.rdiv_mul _ _
  mul_rdiv x y := Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (a := LTerm.op .rdiv (LTerm.op .mul a b) b) fun c => c.pt.mul_rdiv _ _

def colimCocone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cocone F where
  pt := colimLoop F
  ι := { app := fun j => (⟨fun x => Quotient.mk _ (LTerm.leaf ⟨j, x⟩),
            Quotient.sound fun c => Hom.map_unit (c.ι.app j),
            fun o x y => Quotient.sound fun c => Hom.map_op (c.ι.app j) o x y⟩ :
              Hom (F.obj j) (colimLoop F))
         naturality := fun _ _ f => hom_ext _ _ fun x => Quotient.sound fun c =>
            congrArg (fun g => Hom.toFun g x) (c.ι.naturality f) }

def colimIsColimit {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    IsColimit (colimCocone F) where
  desc s := (⟨Quotient.lift (cval s) (fun _ _ h => h s), rfl,
    fun o x y => Quotient.inductionOn₂ x y fun _ _ => rfl⟩ : Hom (colimLoop F) s.pt)
  fac s j := hom_ext _ _ fun x => rfl
  uniq s m hm := hom_ext _ _ fun x => Quotient.inductionOn x fun a => by
    induction a with
    | leaf p => exact congrArg (fun g => Hom.toFun g p.2) (hm p.1)
    | unit => exact Hom.map_unit m
    | op o a b iha ihb =>
      exact (Hom.map_op m o (Quotient.mk _ a) (Quotient.mk _ b)).trans
        (congrArg₂ (s.pt.op o) iha ihb)

end OMA.P_mo_488769

open OMA.P_mo_488769 in
theorem OMA.solution : type_of% @OMA.S_mo_488769.main := by
  exact ⟨⟨fun J _ => ⟨fun F => CategoryTheory.Limits.HasLimit.mk ⟨limCone F, limIsLimit F⟩⟩⟩,
    ⟨fun J _ => ⟨fun F => CategoryTheory.Limits.HasColimit.mk ⟨colimCocone F, colimIsColimit F⟩⟩⟩⟩

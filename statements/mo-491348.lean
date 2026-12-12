import Mathlib

/-!
# Free categories with finite limits and a subobject classifier

Source: https://mathoverflow.net/questions/491348 by Trebor (CC BY-SA).
Credit: @asieke, GPT-6.3 Astra. Alex Kruckman's comment suggests using
the self-pullback. Kevin Carlson points to closure under limits.

We construct a left adjoint on arbitrary small directed graphs and prove
a two-dimensional universal property. Work with chosen terminal objects
and pullbacks, a chosen truth arrow, strict structure-preserving functors
and natural isomorphisms. Every labelling of the graph extends uniquely,
and every invertible change of labels respecting the edges extends uniquely
to a natural isomorphism. Thus restriction is an isomorphism of groupoids.

The convention is that objects are identity arrows. Composition c f g
means f followed by g. Operations off their typing domains are ignored.
A mono is defined by left-to-right cancellation of its postcomposition.
A classifier has the universal pullback property for every mono.
A transformation is indexed by arrows, constant on each source fiber.

The restriction to invertible changes matters. In finite sets, a natural
endomorphism of a logical functor would have to commute with the
characteristic function of the diagonal. Of two unequal pairs of elements,
it cannot identify the entries of one pair but keep the other pair distinct,
since both pairs have the same initial truth value. Thus already a map
on a single three-element label identifying just two of its elements
cannot always extend. The theorem here concerns the groupoid version.
-/

namespace OMA.S_mo_491348

universe u v

structure Ops (A : Type u) where
  s : A → A
  t : A → A
  c : A → A → A
  one : A
  bang : A → A
  p : A → A → A
  q : A → A → A
  lift : A → A → A → A → A

variable {A : Type u} {B : Type v}

namespace Ops

def Hom (C : Ops A) (f x y : A) : Prop := C.s f = x ∧ C.t f = y

def Square (C : Ops A) (f g a b : A) : Prop :=
  C.s a = C.s b ∧ C.t a = C.s f ∧ C.t b = C.s g ∧ C.c a f = C.c b g

def Factors (C : Ops A) (p q a b w : A) : Prop :=
  C.Hom w (C.s a) (C.s p) ∧ C.c w p = a ∧ C.c w q = b

def Terminal (C : Ops A) (x : A) : Prop :=
  C.s x = x ∧ ∀ y, ∃! f, C.Hom f (C.s y) x

def Pullback (C : Ops A) (f g p q : A) : Prop :=
  C.Square f g p q ∧ ∀ a b, C.Square f g a b → ∃! w, C.Factors p q a b w

end Ops

structure LexCat (A : Type u) extends Ops A where
  ss (f) : s (s f) = s f
  st (f) : s (t f) = t f
  ts (f) : t (s f) = s f
  tt (f) : t (t f) = t f
  sc {f g} : t f = s g → s (c f g) = s f
  tc {f g} : t f = s g → t (c f g) = t g
  left (f) : c (s f) f = f
  right (f) : c f (t f) = f
  assoc {f g h} : t f = s g → t g = s h → c (c f g) h = c f (c g h)
  term : toOps.Terminal one
  endMap (f) : toOps.Hom (bang f) (s f) one
  pull {f g} : t f = t g → toOps.Pullback f g (p f g) (q f g)
  med {f g a b} : t f = t g → toOps.Square f g a b →
    toOps.Factors (p f g) (q f g) a b (lift f g a b)

structure Exact (C : LexCat A) (D : LexCat B) (F : A → B) : Prop where
  s (f) : D.s (F f) = F (C.s f)
  t (f) : D.t (F f) = F (C.t f)
  c {f g} : C.t f = C.s g → D.c (F f) (F g) = F (C.c f g)
  term : D.Terminal (F C.one)
  pull {f g} : C.t f = C.t g → D.Pullback (F f) (F g) (F (C.p f g)) (F (C.q f g))

def NatMap (C : LexCat A) (D : LexCat B) (F G a : A → B) : Prop :=
  (∀ f, a (C.s f) = a f) ∧
  (∀ f, D.Hom (a f) (F (C.s f)) (G (C.s f))) ∧
  ∀ f, D.c (F f) (a (C.t f)) = D.c (a f) (G f)


def Mono (C : LexCat A) (m : A) : Prop :=
  ∀ f g, C.t f = C.s m → C.t g = C.s m → C.c f m = C.c g m → f = g

def Invertible (C : LexCat A) (f : A) : Prop :=
  ∃ g, C.Hom g (C.t f) (C.s f) ∧ C.c f g = C.s f ∧ C.c g f = C.t f

structure Model (A : Type u) extends LexCat A where
  truth : A
  chi : A → A
  unit : s truth = one
  classHom {m} : Mono toLexCat m → toOps.Hom (chi m) (t m) (t truth)
  classPB {m} : Mono toLexCat m → toOps.Pullback (chi m) truth m (bang m)
  unique {m f} : Mono toLexCat m → toOps.Hom f (t m) (t truth) →
    toOps.Pullback f truth m (bang m) → f = chi m

structure Strict (C : Model A) (D : Model B) (F : A → B) : Prop
    extends Exact C.toLexCat D.toLexCat F where
  one : F C.one = D.one
  p {a b} : C.t a = C.t b → F (C.p a b) = D.p (F a) (F b)
  q {a b} : C.t a = C.t b → F (C.q a b) = D.q (F a) (F b)
  truth : F C.truth = D.truth

structure Graph (V E : Type u) where
  l : E → V
  r : E → V

variable {V E : Type u}

structure Diagram (G : Graph V E) (D : Model A) where
  obj : V → A
  map : E → A
  ident (v) : D.s (obj v) = obj v
  edge (e) : D.Hom (map e) (obj (G.l e)) (obj (G.r e))

def Free {G : Graph V E} {C : Model A} (I : Diagram G C) : Prop :=
  (∀ {B : Type u} (D : Model B) (J : Diagram G D), ∃! F, Strict C D F ∧
    (∀ v, F (I.obj v) = J.obj v) ∧ (∀ e, F (I.map e) = J.map e)) ∧
  ∀ {B : Type u} (D : Model B) (F K : A → B), Strict C D F → Strict C D K →
    ∀ a : V → B, (∀ v, D.Hom (a v) (F (I.obj v)) (K (I.obj v))) →
      (∀ v, Invertible D.toLexCat (a v)) →
      (∀ e, D.c (F (I.map e)) (a (G.r e)) = D.c (a (G.l e)) (K (I.map e))) →
      ∃! b, NatMap C.toLexCat D.toLexCat F K b ∧
        (∀ f, Invertible D.toLexCat (b f)) ∧ ∀ v, b (I.obj v) = a v

theorem main : ∀ {V E : Type u} (G : Graph V E),
    ∃ (A : Type u) (C : Model A) (I : Diagram G C), Free I := by
  sorry

end OMA.S_mo_491348

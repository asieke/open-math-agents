import Mathlib

/-!
# Finite presentations and sections in Kelly's tensor product

Source: https://mathoverflow.net/questions/142304 by Martin Brandenburg (CC BY-SA).
Credit: @asieke, GPT-6.3 Astra.
We use the separately left exact description in the question. Compare
D. Schäppi, Ind-abelian categories and quasi-coherent sheaves, Lemma 6.5,
for presentations under an ind-abelian hypothesis.

Work on a small skeleton. The indexing preadditive category is
I = (C ⊗ₖ D)ᵒᵖ. Use as tests all pairs obtained by reversing a cokernel
and the map it kills in either variable with the other variable fixed.
We allow any small preadditive I and any such system of tests. This
also avoids a dependence on choices of bases of tensor products of homs.

An object is an additive functor on I that sends each test to a kernel.
We spell out the operations on elements. Additive inverses and the
k-action are already given by the actions of -𝟙 and λ𝟙. Naturality
therefore gives linearity as well. Pure tensors represent evaluations
by Yoneda. They belong to the model category since tensoring vector
spaces over a field preserves kernels. Kelly's product is the closure
of these tensors under finite colimits there. We express finite
colimits by their universal property on finite graphs.

A list of generators sorted by pairs and a list of equations of the
forms x = 0, x + y = z and f x = y present the cokernel in the question.
Indeed each generator contributes one pure summand and each equation
one summand mapping in by its row of coefficients. Applying Hom(-,N)
gives exactly the assignment condition below. General finite matrices
can equally be written this way by naming partial sums. For existence we may
index generators by their actual values. For computing morphisms the
input can use arbitrary labels, even if they denote coincident values.
The calculus depends only on the supplied labels, equations and tests.

For the second question we give a calculus for sections. Its only
extra operation is lifting along one of the indicated monomorphisms
when the next restriction vanishes. Equality and definedness are
simultaneous finite derivations. This is a description by generators
and rules, with no decidability requirement.
-/

namespace OMA.S_mo_142304
open CategoryTheory

universe u
variable {I : Type u} [SmallCategory I] [Preadditive I]

structure Test (I : Type u) [SmallCategory I] where
  a : I
  b : I
  c : I
  q : a ⟶ b
  r : b ⟶ c

structure Obj (K : Set (Test I)) where
  F : I → Type u
  z (i : I) : F i
  add {i : I} : F i → F i → F i
  act {i j : I} : (i ⟶ j) → F i → F j
  unit {i} (x : F i) : add x (z i) = x
  comm {i} (x y : F i) : add x y = add y x
  assoc {i} (x y w : F i) : add (add x y) w = add x (add y w)
  one {i} (x : F i) : act (𝟙 i) x = x
  comp {i j l} (f : i ⟶ j) (g : j ⟶ l) (x : F i) : act (f ≫ g) x = act g (act f x)
  zeroMap {i j} (x : F i) : act (0 : i ⟶ j) x = z j
  sumMap {i j} (f g : i ⟶ j) (x : F i) : act (f + g) x = add (act f x) (act g x)
  mapZero {i j} (f : i ⟶ j) : act f (z i) = z j
  mapSum {i j} (f : i ⟶ j) (x y : F i) : act f (add x y) = add (act f x) (act f y)
  mono (e : K) : Function.Injective (act e.val.q)
  kill (e : K) (x : F e.val.a) : act e.val.r (act e.val.q x) = z e.val.c
  lift (e : K) (x : F e.val.b) : act e.val.r x = z e.val.c → ∃ y, act e.val.q y = x

variable {K : Set (Test I)}
abbrev Assign (M N : Obj K) := ∀ i, M.F i → N.F i

structure Hom (M N : Obj K) where
  app : Assign M N
  zero (i : I) : app i (M.z i) = N.z i
  plus {i} (x y : M.F i) : app i (M.add x y) = N.add (app i x) (app i y)
  nat {i j} (f : i ⟶ j) (x : M.F i) : app j (M.act f x) = N.act f (app i x)

def Pure (M : Obj K) : Prop :=
  ∃ (i : I) (x : M.F i), ∀ (N : Obj K) (y : N.F i), ∃! f : Hom M N, f.app i x = y

structure Diagram (K : Set (Test I)) where
  J : Type u
  A : Type u
  vertices : Finite J
  arrows : Finite A
  src : A → J
  dst : A → J
  obj : J → Obj K
  arr (a : A) : Hom (obj (src a)) (obj (dst a))

structure Cone (D : Diagram K) (M : Obj K) where
  leg (j : D.J) : Hom (D.obj j) M
  glue (a : D.A) (i : I) (x : (D.obj (D.src a)).F i) :
    (leg (D.dst a)).app i ((D.arr a).app i x) = (leg (D.src a)).app i x

def Colim {D : Diagram K} {M : Obj K} (C : Cone D M) : Prop :=
  ∀ (N : Obj K) (c : Cone D N), ∃! f : Hom M N,
    ∀ j i x, f.app i ((C.leg j).app i x) = (c.leg j).app i x

def Kelly (M : Obj K) : Prop :=
  ∀ P : Obj K → Prop, (∀ X, Pure X → P X) →
    (∀ (D : Diagram K) (X : Obj K) (C : Cone D X), Colim C → (∀ j, P (D.obj j)) → P X) → P M

inductive Row (M : Obj K) where
  | zero (i : I)
  | plus {i : I} (x y : M.F i)
  | act {i j : I} (f : i ⟶ j) (x : M.F i)

variable {M N : Obj K}

def Row.holds (a : Assign M N) : Row M → Prop
  | .zero i => a i (M.z i) = N.z i
  | .plus x y => a _ (M.add x y) = N.add (a _ x) (a _ y)
  | .act f x => a _ (M.act f x) = N.act f (a _ x)

abbrev Names (M : Obj K) := Set (Σ i, M.F i)

def Row.uses (G : Names M) : Row M → Prop
  | .zero i => ⟨i, M.z i⟩ ∈ G
  | .plus (i := i) x y => ⟨i,x⟩ ∈ G ∧ ⟨i,y⟩ ∈ G ∧ ⟨i,M.add x y⟩ ∈ G
  | .act (i := i) (j := j) f x => ⟨i,x⟩ ∈ G ∧ ⟨j,M.act f x⟩ ∈ G

def Agree (G : Names M) (a b : Assign M N) : Prop :=
  ∀ i x, (⟨i,x⟩ : Σ i, M.F i) ∈ G → a i x = b i x

structure Presentation (M : Obj K) where
  G : Names M
  R : Set (Row M)
  fg : G.Finite
  fr : R.Finite
  useRows : ∀ r ∈ R, r.uses G
  universal : ∀ (N : Obj K) (a : Assign M N), (∀ r ∈ R, r.holds a) →
    ∃! f : Hom M N, Agree G f.app a


/-- A table with arbitrary, possibly redundant, formal labels. -/
inductive Equation (V : I → Type u) where
  | zero {i : I} (x : V i)
  | plus {i : I} (x y z : V i)
  | act {i j : I} (f : i ⟶ j) (x : V i) (y : V j)

variable {V : I → Type u}

def Equation.holds (a : ∀ i, V i → M.F i) : Equation V → Prop
  | .zero (i := i) x => a i x = M.z i
  | .plus x y z => a _ z = M.add (a _ x) (a _ y)
  | .act f x y => a _ y = M.act f (a _ x)

def Equation.uses (G : Set (Σ i, V i)) : Equation V → Prop
  | .zero (i := i) x => ⟨i,x⟩ ∈ G
  | .plus (i := i) x y z => ⟨i,x⟩ ∈ G ∧ ⟨i,y⟩ ∈ G ∧ ⟨i,z⟩ ∈ G
  | .act (i := i) (j := j) _ x y => ⟨i,x⟩ ∈ G ∧ ⟨j,y⟩ ∈ G

structure Input (K : Set (Test I)) where
  V : I → Type u
  G : Set (Σ i, V i)
  R : Set (Equation V)
  fg : G.Finite
  fr : R.Finite
  useRows : ∀ r ∈ R, r.uses G

structure Presents (P : Input K) (M : Obj K) where
  name : ∀ i, P.V i → M.F i
  valid : ∀ r ∈ P.R, r.holds (M := M) name
  universal : ∀ (N : Obj K) (a : ∀ i, P.V i → N.F i),
    (∀ r ∈ P.R, r.holds (M := N) a) →
    ∃! f : Hom M N, ∀ i x, (⟨i,x⟩ : Σ i, P.V i) ∈ P.G → f.app i (name i x) = a i x

variable {P : Input K}

inductive Term (P : Input K) : I → Type u where
  | var {i : I} (x : P.V i) : Term P i
  | zero (i : I) : Term P i
  | plus {i : I} (x y : Term P i) : Term P i
  | act {i j : I} (f : i ⟶ j) (x : Term P i) : Term P j
  | back (e : K) (x : Term P e.val.b) : Term P e.val.a

/-- Partial equivalence. Both sides of a derivable equation are defined. -/
inductive Der (P : Input K) : {i : I} → Term P i → Term P i → Prop where
  | gen {i} (x : P.V i) : (⟨i,x⟩ : Σ i, P.V i) ∈ P.G → Der P (.var x) (.var x)
  | zero (i : I) : Der P (.zero i) (.zero i)
  | sym {i} {x y : Term P i} : Der P x y → Der P y x
  | tr {i} {x y z : Term P i} : Der P x y → Der P y z → Der P x z
  | add {i} {x x' y y' : Term P i} : Der P x x' → Der P y y' → Der P (.plus x y) (.plus x' y')
  | act {i j} (f : i ⟶ j) {x y : Term P i} : Der P x y → Der P (.act f x) (.act f y)
  | row0 {i} (x : P.V i) : .zero x ∈ P.R → Der P (.var x) (.zero i)
  | rowA {i} (x y z : P.V i) : .plus x y z ∈ P.R →
      Der P (.var z) (.plus (.var x) (.var y))
  | rowF {i j} (f : i ⟶ j) (x : P.V i) (y : P.V j) : .act f x y ∈ P.R →
      Der P (.var y) (.act f (.var x))
  | unit {i} {x : Term P i} : Der P x x → Der P (.plus x (.zero i)) x
  | comm {i} {x y : Term P i} : Der P x x → Der P y y → Der P (.plus x y) (.plus y x)
  | assoc {i} {x y w : Term P i} : Der P x x → Der P y y → Der P w w →
      Der P (.plus (.plus x y) w) (.plus x (.plus y w))
  | one {i} {x : Term P i} : Der P x x → Der P (.act (𝟙 i) x) x
  | comp {i j l} (f : i ⟶ j) (g : j ⟶ l) {x : Term P i} : Der P x x →
      Der P (.act (f ≫ g) x) (.act g (.act f x))
  | zeroMap {i j} {x : Term P i} : Der P x x → Der P (.act (0 : i ⟶ j) x) (.zero j)
  | sumMap {i j} (f g : i ⟶ j) {x : Term P i} : Der P x x →
      Der P (.act (f+g) x) (.plus (.act f x) (.act g x))
  | mapZero {i j} (f : i ⟶ j) : Der P (.act f (.zero i)) (.zero j)
  | mapSum {i j} (f : i ⟶ j) {x y : Term P i} : Der P x x → Der P y y →
      Der P (.act f (.plus x y)) (.plus (.act f x) (.act f y))
  | mono (e : K) {x y : Term P e.val.a} : Der P x x → Der P y y →
      Der P (.act e.val.q x) (.act e.val.q y) → Der P x y
  | kill (e : K) {x : Term P e.val.a} : Der P x x →
      Der P (.act e.val.r (.act e.val.q x)) (.zero e.val.c)
  | back (e : K) {x : Term P e.val.b} : Der P x x →
      Der P (.act e.val.r x) (.zero e.val.c) → Der P (.back e x) (.back e x)
  | solve (e : K) {x : Term P e.val.b} : Der P x x →
      Der P (.act e.val.r x) (.zero e.val.c) → Der P (.act e.val.q (.back e x)) x

noncomputable def Obj.inv (M : Obj K) (e : K) (x : M.F e.val.b) : M.F e.val.a := by
  classical
  exact if h : M.act e.val.r x = M.z e.val.c then (M.lift e x h).choose else M.z e.val.a

noncomputable def ev (d : Presents P M) : {i : I} → Term P i → M.F i
  | i, .var x => d.name i x
  | i, .zero _ => M.z i
  | _, .plus x y => M.add (ev d x) (ev d y)
  | _, .act f x => M.act f (ev d x)
  | _, .back e x => M.inv e (ev d x)

/-- Sections of a presented object are exactly the derivably defined
terms modulo derivable equality. A hom from a pure tensor is a section.
For a general presented source, take a finite tuple of such sections
satisfying its rows, by the universal property of Presentation. -/
def Sections (d : Presents P M) : Prop :=
  (∀ i (x : M.F i), ∃ t : Term P i, Der P t t ∧ ev d t = x) ∧
  (∀ i (x y : Term P i), Der P x x → Der P y y → (Der P x y ↔ ev d x = ev d y))

theorem main : ∀ (I : Type u) [SmallCategory I] [Preadditive I] (K : Set (Test I))
    (M : Obj K),
    (Kelly M → Nonempty (Presentation M)) ∧
    (∀ (P : Input K) (d : Presents P M), Sections d) := by
  sorry

end OMA.S_mo_142304

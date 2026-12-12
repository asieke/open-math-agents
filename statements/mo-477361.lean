import Mathlib

/-!
# The comparison in Rosebrugh and Wood's coend calculation

Source: https://mathoverflow.net/questions/477361 (varkor, CC BY-SA).
Formalization by @asieke with GPT-6.3 Astra.

This asks *why* (A) follows. The context omitted from the question
matters. We give a criterion for (A), a derivation in the presence
of a collage comparison, and a counterexample under just the
hypotheses in the post. There is no claim against the original paper.

Use the direction of cells in L and N (the equipment in the post
is between the co-duals). Write A = L(M,X), B = N(M,X), C = N(T,X).
J includes maps, Q restricts along q, Y is p* f. We can quantify over
these local data without imposing any equipment axioms in the general
calculation. The quotient below is the Set coend, with its actual
sliding identifications. The map of (A) is composition after restriction.
-/

namespace OMA.S_mo_477361
open CategoryTheory

universe u v w z u' v' w' z'

section
variable {A : Type u} {B : Type v} {C : Type w}
  [Category.{u'} A] [Category.{v'} B] [Category.{w'} C]
  (J : A ⥤ B) (Q : B ⥤ C) (Y : B) (g : C)

abbrev Factor := Σ h : A, (J.obj h ⟶ Y) × (g ⟶ Q.obj (J.obj h))

inductive Slide : Factor J Q Y g → Factor J Q Y g → Prop where
  | move {h k : A} (r : h ⟶ k) (b : J.obj k ⟶ Y) (a : g ⟶ Q.obj (J.obj h)) :
      Slide ⟨h,J.map r ≫ b,a⟩ ⟨k,b,a ≫ Q.map (J.map r)⟩

abbrev Integral := Quot (Slide J Q Y g)

def compose (x : Factor J Q Y g) : g ⟶ Q.obj Y := x.2.2 ≫ Q.map x.2.1

def IsComparison (φ : Integral J Q Y g → (g ⟶ Q.obj Y)) : Prop :=
  ∀ x, φ (Quot.mk _ x) = compose J Q Y g x

def ConnectedFibres : Prop :=
  (∀ d : g ⟶ Q.obj Y, ∃ x, compose J Q Y g x = d) ∧
  ∀ x y, compose J Q Y g x = compose J Q Y g y → Relation.EqvGen (Slide J Q Y g) x y

/- The positive calculation. Put D = L(S,X), P = restriction along p,
F = q p* applied to maps. The unit of the mate bijection induces η.
The last two fields are the object and arrow parts needed from
comparison into the comma category. It is enough to realize objects
with source g. In particular no object Y in the image of J is required. -/
structure Collage {D : Type z} [Category.{z'} D] (P : A ⥤ D) (F : D ⥤ C) (f : D) where
  mate (h : A) : (J.obj h ⟶ Y) ≃ (P.obj h ⟶ f)
  natural {h k : A} (r : h ⟶ k) (b : J.obj k ⟶ Y) :
    mate h (J.map r ≫ b) = P.map r ≫ mate k b
  e : F.obj f ≅ Q.obj Y
  η : (J ⋙ Q) ⟶ P ⋙ F
  compat (h : A) (b : J.obj h ⟶ Y) :
    Q.map b = η.app h ≫ F.map (mate h b) ≫ e.hom
  realize (s : D) (γ : g ⟶ F.obj s) : ∃ (h : A) (c : P.obj h ≅ s)
    (d : g ≅ Q.obj (J.obj h)), d.hom ≫ η.app h ≫ F.map c.hom = γ
  lift {h k : A} (x : P.obj h ⟶ P.obj k) (y : Q.obj (J.obj h) ⟶ Q.obj (J.obj k)) :
    y ≫ η.app k = η.app h ≫ F.map x → ∃ r : h ⟶ k, P.map r = x ∧ Q.map (J.map r) = y

end

/- In the countermodel L^co is sets with discrete homs, N^co is relations
ordered by inclusion. Graphs are left adjoints. The homs of N are
therefore reverse inclusions. Use Type 0 throughout the example. -/
namespace Graph
abbrev Rel (S T : Type) := S → T → Prop
variable {S T U V M X : Type}
def gr (p : S → T) : Rel S T := fun s t => p s = t
def conv (p : S → T) : Rel T S := fun t s => p s = t
def mul (r : Rel S T) (s : Rel T U) : Rel S U := fun x z => ∃ y, r x y ∧ s y z
def sub (r s : Rel S T) : Prop := ∀ x y, r x y → s x y

def Equipment : Prop :=
  (∀ (A B C D : Type) (r : Rel A B) (s : Rel B C) (t : Rel C D),
    mul (mul r s) t = mul r (mul s t)) ∧
  (∀ (A B : Type) (r : Rel A B), mul Eq r = r ∧ mul r Eq = r) ∧
  (∀ (A B C : Type) (r r' : Rel A B) (s s' : Rel B C), sub r r' → sub s s' →
    sub (mul r s) (mul r' s')) ∧
  (∀ A : Type, gr (@id A) = Eq) ∧
  (∀ (A B C : Type) (p : A → B) (q : B → C), mul (gr p) (gr q) = gr (q ∘ p)) ∧
  (∀ (A B : Type) (p r : A → B), sub (gr p) (gr r) ↔ p = r) ∧
  (∀ (A B : Type) (p : A → B), sub Eq (mul (gr p) (conv p)) ∧ sub (mul (conv p) (gr p)) Eq)

/-- Representably a two-sided discrete fibration of discrete categories.
Arrows are equalities. Lifts at either leg exist uniquely, fix the
other leg, and every arrow factors uniquely as the specified lifts. -/
def Codiscrete (p : S → M) (q : T → M) : Prop :=
  ∀ (Z : Type) (h : M → Z),
  (∀ a : S → Z, a = h ∘ p → ∃! k : M → Z, k = h ∧ k ∘ p = a ∧ k ∘ q = h ∘ q) ∧
  (∀ b : T → Z, h ∘ q = b → ∃! k : M → Z, h = k ∧ k ∘ q = b ∧ k ∘ p = h ∘ p) ∧
  (∀ k : M → Z, h = k → ∃! l : M → Z, h = l ∧ l = k ∧ l ∘ p = k ∘ p ∧ l ∘ q = h ∘ q)

/-- The actual coend in this equipment. The indexing category is
discrete so the only slides are identities. The factors are thin homs. -/
def LHS (p : S → M) (q : T → M) (f : S → X) (g : T → X) :=
  {h : M → X // sub (mul (conv p) (gr f)) (gr h) ∧ sub (mul (gr q) (gr h)) (gr g)}

def RHS (p : S → M) (q : T → M) (f : S → X) (g : T → X) :=
  sub (mul (gr q) (mul (conv p) (gr f))) (gr g)

def Pushout (p : S → M) (q : T → M) : Prop :=
  ∀ (Y : Type) (a : S → Y) (b : T → Y), (∀ s t, p s = q t → a s = b t) →
    ∃! h : M → Y, h ∘ p = a ∧ h ∘ q = b
end Graph

open OMA.S_mo_477361.Graph in
theorem main :
    (∀ {A : Type u} {B : Type v} {C : Type w}
      [Category.{u'} A] [Category.{v'} B] [Category.{w'} C]
      (J : A ⥤ B) (Q : B ⥤ C) (Y : B) (g : C),
      ∃! φ : Integral J Q Y g → (g ⟶ Q.obj Y), IsComparison J Q Y g φ ∧
        (Function.Bijective φ ↔ ConnectedFibres J Q Y g) ∧
        (∀ {D : Type z} [Category.{z'} D] (P : A ⥤ D) (F : D ⥤ C) (f : D),
          Collage J Q Y g P F f → Function.Bijective φ)) ∧
    Equipment ∧
    (∀ {S T M : Type} (p : S → M) (q : T → M), Codiscrete p q ∧
      ((∀ (X : Type) (f : S → X) (g : T → X), Nonempty (LHS p q f g ≃ PLift (RHS p q f g))) ↔
        Pushout p q)) ∧
    (∃ (p : Bool → Bool) (q : Unit → Bool) (f : Bool → Bool) (g : Unit → Bool),
      Codiscrete p q ∧ (∀ m, (∃ s, p s = m) ∨ (∃ t, q t = m)) ∧
      IsEmpty (LHS p q f g) ∧ RHS p q f g) := by
  sorry

end OMA.S_mo_477361

import OMAStatements.S_mo_477361
import Mathlib

/-!
# Restriction to maps in a coend

Proof by @asieke with GPT-6.3 Astra. Source and conventions in the statement.

The subtlety is the index of the coend. Mate the first component under
p ⊣ p*. For a collage, h is described by its two restrictions and a
comparison cell. Realize the composite by an object with the desired
ends, then slide to it via the object realizing just the initial part
of the cell. Thus all factorizations of the composite are identified.
A bare equipment need not have this property, as the last example shows.
-/

namespace RoseCalc
open OMA.S_mo_477361 CategoryTheory

universe u v w z u' v' w' z'

section
variable {A : Type u} {B : Type v} {C : Type w}
  [Category.{u'} A] [Category.{v'} B] [Category.{w'} C]
  {J : A ⥤ B} {Q : B ⥤ C} {Y : B} {g : C}

theorem cmp : ∃ φ, IsComparison J Q Y g φ := by
  refine ⟨Quot.lift (compose J Q Y g) ?_, fun _ => rfl⟩
  intro x y h
  cases h
  simp [compose]

theorem crit (φ) (hφ : IsComparison J Q Y g φ) :
    Function.Bijective φ ↔ ConnectedFibres J Q Y g := by
  constructor
  · intro H
    constructor
    · intro d
      obtain ⟨x,rfl⟩ := H.2 d
      induction x using Quot.inductionOn with
      | _ x => exact ⟨x,(hφ x).symm⟩
    · intro x y h
      exact Quot.eq.mp (H.1 ((hφ x).trans (h.trans (hφ y).symm)))
  · rintro ⟨a,b⟩
    constructor
    · intro x y
      induction x using Quot.inductionOn with
      | _ x =>
        induction y using Quot.inductionOn with
        | _ y =>
          rw [hφ,hφ]
          exact fun h => Quot.eq.mpr (b x y h)
    · intro d
      obtain ⟨x,rfl⟩ := a d
      exact ⟨_,hφ x⟩

variable {D : Type z} [Category.{z'} D] {P : A ⥤ D} {F : D ⥤ C} {f : D}
  (m : Collage J Q Y g P F f)

include m in
theorem canonical (δ : g ⟶ Q.obj Y) :
    ∃ x : Factor J Q Y g, compose J Q Y g x = δ ∧
      ∀ y, compose J Q Y g y = δ → Quot.mk (Slide J Q Y g) y = Quot.mk _ x := by
  obtain ⟨k,b,d,hk⟩ := m.realize f (δ ≫ m.e.inv)
  let bk := (m.mate k).symm b.hom
  have hb : m.mate k bk = b.hom := Equiv.apply_symm_apply _ _
  refine ⟨⟨k,bk,d.hom⟩,?_,?_⟩
  · change d.hom ≫ Q.map bk = δ
    rw [m.compat,hb,← Category.assoc,← Category.assoc,Category.assoc d.hom,hk]
    simp
  rintro ⟨h,bh,a⟩ H
  change a ≫ Q.map bh = δ at H
  obtain ⟨t,c,l,ht⟩ := m.realize (P.obj h) (a ≫ m.η.app h)
  have ht' : l.inv ≫ a ≫ m.η.app h = m.η.app t ≫ F.map c.hom := by
    rw [← ht, Iso.inv_hom_id_assoc]
  obtain ⟨i,hi,hi'⟩ := m.lift (h := t) (k := h) c.hom (l.inv ≫ a)
    (by rw [Category.assoc,ht'])
  have hh : d.hom ≫ m.η.app k ≫ F.map b.hom =
      a ≫ m.η.app h ≫ F.map (m.mate h bh) := by
    rw [hk, ← H,m.compat]
    simp
  obtain ⟨j,hj,hj'⟩ := m.lift (h := t) (k := k)
    (c.hom ≫ m.mate h bh ≫ b.inv) (l.inv ≫ d.hom) (by
      rw [Category.assoc, F.map_comp, F.map_comp,← Category.assoc (m.η.app t),
        ← ht', Category.assoc, Category.assoc, ← Category.assoc (m.η.app h), ← Category.assoc a,
        hh.symm]
      simp)
  have eq : J.map i ≫ bh = J.map j ≫ bk := by
    apply (m.mate t).injective
    rw [m.natural,m.natural,hi,hj,hb]
    simp
  have L := Quot.sound (Slide.move (J := J) (Q := Q) i bh l.hom)
  have R := Quot.sound (Slide.move (J := J) (Q := Q) j bk l.hom)
  rw [hi', Iso.hom_inv_id_assoc,eq] at L
  rw [hj', Iso.hom_inv_id_assoc] at R
  exact L.symm.trans R

end

open OMA.S_mo_477361.Graph

theorem graphs : Equipment := by
  refine ⟨?_,?_,?_,fun _ => rfl,?_,?_,?_⟩
  · intro A B C D r s t
    funext x z
    apply propext
    constructor
    · rintro ⟨c,⟨b,H,G⟩,E⟩
      exact ⟨b,H,c,G,E⟩
    · rintro ⟨b,H,c,G,E⟩
      exact ⟨c,⟨b,H,G⟩,E⟩
  · intro A B r
    constructor <;> funext x z <;> simp [mul]
  · intro A B C r r' s s' h k x z
    rintro ⟨y,u,v⟩
    exact ⟨y,h _ _ u,k _ _ v⟩
  · intro A B C p q
    funext x z
    simp [mul, gr]
  · intro A B p r
    exact ⟨fun H => funext (fun x => (H x (p x) rfl).symm), by rintro rfl x y h; exact h⟩
  · intro A B p
    constructor
    · rintro x _ rfl
      exact ⟨p x,rfl,rfl⟩
    · rintro x y ⟨z,a,b⟩
      exact Eq.trans (Eq.symm a) b

variable {S T M X : Type}

theorem codisc (p : S → M) (q : T → M) : Codiscrete p q := by
  intro Z h
  refine ⟨?_,?_,?_⟩
  · rintro _ rfl
    exact ⟨h,⟨rfl,rfl,rfl⟩,fun _ hh => hh.1⟩
  · rintro _ rfl
    exact ⟨h,⟨rfl,rfl,rfl⟩,fun _ hh => hh.1.symm⟩
  · rintro _ rfl
    exact ⟨h,⟨rfl,rfl,rfl,rfl⟩,fun _ hh => hh.1.symm⟩

theorem extendIff (p : S → M) (q : T → M) (f : S → X) (g : T → X) (h : M → X) :
    (sub (mul (conv p) (gr f)) (gr h) ∧ sub (mul (gr q) (gr h)) (gr g)) ↔
      h ∘ p = f ∧ h ∘ q = g := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨funext fun s => a _ _ ⟨s,rfl,rfl⟩,funext fun t => (b _ _ ⟨q t,rfl,rfl⟩).symm⟩
  · rintro ⟨rfl,rfl⟩
    constructor
    · rintro x y ⟨s,rfl,rfl⟩
      rfl
    · rintro x y ⟨t,rfl,rfl⟩
      rfl

theorem agree (p : S → M) (q : T → M) (f : S → X) (g : T → X) :
    RHS p q f g ↔ (∀ s t, p s = q t → f s = g t) := by
  constructor
  · intro H s t hs
    exact (H t (f s) ⟨q t,rfl,s,hs,rfl⟩).symm
  · intro H
    rintro t x ⟨m,rfl,s,hs,rfl⟩
    exact (H s t hs).symm

theorem glue (p : S → M) (q : T → M) :
    (∀ (X : Type) (f : S → X) (g : T → X), Nonempty (LHS p q f g ≃ PLift (RHS p q f g))) ↔
      Pushout p q := by
  constructor
  · intro H X f g hf
    obtain ⟨e⟩ := H X f g
    let a := e.symm ⟨(agree p q f g).mpr hf⟩
    refine ⟨a.val,(extendIff p q f g _).mp a.property,?_⟩
    intro h hh
    let b : LHS p q f g := ⟨h,(extendIff p q f g _).mpr hh⟩
    exact congrArg Subtype.val (show b = a from e.injective (Subsingleton.elim _ _))
  · intro H X f g
    let l : LHS p q f g → PLift (RHS p q f g) := fun h => ⟨by
      obtain ⟨a,b⟩ := (extendIff p q f g h.val).mp h.property
      exact (agree p q f g).mpr fun s t hs =>
        (congrFun a s).symm.trans ((congrArg h.val hs).trans (congrFun b t))⟩
    refine ⟨Equiv.ofBijective l ⟨?_,?_⟩⟩
    · intro a b _
      exact Subtype.ext ((H X f g ((agree _ _ _ _).mp (l a).down)).unique
        ((extendIff _ _ _ _ _).mp a.property) ((extendIff _ _ _ _ _).mp b.property))
    · intro a
      obtain ⟨h,hh,_⟩ := H X f g ((agree _ _ _ _).mp a.down)
      exact ⟨⟨h,(extendIff _ _ _ _ _).mpr hh⟩, Subsingleton.elim _ _⟩

end RoseCalc

open OMA.S_mo_477361 OMA.S_mo_477361.Graph RoseCalc CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  refine ⟨?_,graphs,fun p q => ⟨codisc p q,glue p q⟩,?_⟩
  · intro A B C ca cb cc J Q Y g
    obtain ⟨φ,hφ⟩ := cmp (J := J) (Q := Q) (Y := Y) (g := g)
    refine ⟨φ,⟨hφ,crit φ hφ,?_⟩,?_⟩
    · intro D cd P F f m
      rw [crit φ hφ]
      refine ⟨fun d => ?_,fun x y h => ?_⟩
      · obtain ⟨x,hx,_⟩ := canonical m d
        exact ⟨x,hx⟩
      · obtain ⟨t,_,ht⟩ := canonical m (compose J Q Y g y)
        exact Quot.eq.mp ((ht x h).trans (ht y rfl).symm)
    · intro ψ hψ
      funext x
      induction x using Quot.inductionOn with
      | _ x => exact (hψ.1 x).trans (hφ x).symm
  · refine ⟨fun _ => false, fun _ => true,id,fun _ => false,codisc _ _,?_,?_,?_⟩
    · rintro (_|_)
      · exact Or.inl ⟨false,rfl⟩
      · exact Or.inr ⟨(),rfl⟩
    · refine ⟨fun h => ?_⟩
      have H := ((extendIff (fun _ : Bool => false) (fun _ : Unit => true) id
        (fun _ => false) h.val).mp h.property).1
      exact Bool.false_ne_true ((congrFun H false).symm.trans (congrFun H true))
    · rw [agree]
      intro s t h
      cases h

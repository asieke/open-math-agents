import OMAStatements.S_mo_268367

/-!
# Reconstructing algebra structures from the weighted free probes

Source: https://mathoverflow.net/questions/268367 by fosco.
For the ordinary Eilenberg–Moore and Kleisli comparison see Riehl,
Category Theory in Context, §5.2. We use Mathlib's Monad.Algebra and
spell out the transpose of the free-forgetful adjunction on carriers.

First construct a branch out of the image of each probe. Composition
of the given action with the chosen image isomorphism evaluates the
branch on every generalized element. Its compatibility with restriction
makes these branches an ordinary cocone. Applying density once assembles
the algebra. Joint epimorphy after two applications proves associativity.
Apply the same test to all maps between free algebras to obtain density.

In Cat, marking the three edges of a composable pair suffices. Constant
pairs detect objects, the outer edge detects composition and the two
inner edges together determine the pair.
-/

open CategoryTheory OMA.S_mo_268367
namespace ProbeProof
noncomputable section
universe w v u
variable {I : Type w} {C : Type u} [Category.{v} C] {P : I → C} {T : CategoryTheory.Monad C}
  {X Y : C}

lemma separate {H : C ⥤ C} (h : Expansion P H) : Separates P H := by
  intro X Y a b he
  have hu := h X Y (fun _ x => H.map x ≫ b) (by
    intro i j f x
    rw [H.map_comp, Category.assoc])
  exact hu.unique he (fun _ _ => rfl)

lemma base (h : Dense P) {a b : X ⟶ Y}
    (he : ∀ i (x : P i ⟶ X), x ≫ a = x ≫ b) : a = b :=
  separate h X Y a b he

lemma monadUnit (f : X ⟶ Y) : f ≫ T.η.app Y = T.η.app X ≫ T.map f :=
  CategoryTheory.Monad.unit_naturality C T f

lemma monadMul (f : X ⟶ Y) : T.map (T.map f) ≫ T.μ.app Y = T.μ.app X ≫ T.map f :=
  CategoryTheory.Monad.mu_naturality C T f

lemma restrict (P : I → C) {a : T.obj X ⟶ X} (h : AlgebraLaws T X a) :
    ModuleLaws P T X (acts P T a) := by
  constructor
  · intro i j f x
    simp only [acts, Category.assoc]
    rw [← Category.assoc (T.η.app _), ← monadUnit, Category.assoc, h.1, Category.comp_id]
  · intro i j k f g x
    simp only [acts, Functor.map_comp, Category.assoc]
    rw [← h.2, ← Category.assoc (T.map (T.map x)), monadMul, Category.assoc]

variable {b : Action P T X}

lemma pre (h : ModuleLaws P T X b) {i j k} (f : P i ⟶ P j)
    (g : P j ⟶ T.obj (P k)) (x : P k ⟶ X) :
    f ≫ b j k g x = b i k (f ≫ g) x := by
  rw [← h.1, h.2, Category.assoc, ← Category.assoc (T.η.app _), ← monadUnit,
    Category.assoc, T.left_unit]
  simp

lemma post (h : ModuleLaws P T X b) {i j k} (f : P i ⟶ T.obj (P j))
    (g : P j ⟶ P k) (x : P k ⟶ X) :
    b i k (f ≫ T.map g) x = b i j f (g ≫ x) := by
  rw [← h.1 j k g x, h.2, Functor.map_comp, Category.assoc (T.map g), T.right_unit]
  simp

variable (B : Basis P T)
def branch (B : Basis P T) (b : Action P T X) (j : I) (x : P j ⟶ X) :
    T.obj (P j) ⟶ X :=
  (B.image j).inv ≫ b (B.shift j) j (B.image j).hom x

lemma branch_ev (h : ModuleLaws P T X b) {i j} (f : P i ⟶ T.obj (P j)) (x : P j ⟶ X) :
    f ≫ branch B b j x = b i j f x := by
  rw [branch, ← Category.assoc, pre h]
  simp

lemma joint (B : Basis P T) {j : I} {a b : T.obj (P j) ⟶ Y}
    (h : ∀ i (f : P i ⟶ T.obj (P j)), f ≫ a = f ≫ b) : a = b :=
  (cancel_epi (B.image j).hom).mp (h _ _)

lemma assembly (h : ModuleLaws P T X b) :
    ∃! a : T.obj X ⟶ X, ∀ j (x : P j ⟶ X), T.map x ≫ a = branch B b j x := by
  apply B.first X X (branch B b)
  intro i j g x
  apply joint B
  intro k f
  rw [branch_ev B h, ← Category.assoc, branch_ev B h, post h]
end
end ProbeProof

open CategoryTheory OMA.S_mo_268367
namespace ProbeProof
noncomputable section
universe w v u
variable {I : Type w} {C : Type u} [Category.{v} C] {P : I → C} {T : CategoryTheory.Monad C}
  {X Y : C}

variable (B : Basis P T) {a : T.obj X ⟶ X} {b : Action P T X}

include B in
lemma realizeLaws (h : ModuleLaws P T X b) (e : acts P T a = b) :
    AlgebraLaws T X a := by
  subst b
  constructor
  · apply base B.dense
    intro i x
    have u := h.1 i i (𝟙 _) x
    simp only [acts, Category.id_comp] at u
    erw [← Category.assoc, monadUnit (T := T) (Y := X) x, Category.assoc, u, Category.comp_id]
  · apply B.second X X
    intro k x
    change T.map (T.map x) ≫ T.μ.app X ≫ a = T.map (T.map x) ≫ T.map a ≫ a
    rw [← Category.assoc, monadMul, Category.assoc]
    have step {j} (g : P j ⟶ T.obj (P k)) :
        T.map g ≫ T.μ.app (P k) ≫ T.map x ≫ a =
        T.map g ≫ T.map (T.map x) ≫ T.map a ≫ a := by
      apply joint B
      intro i f
      have hu := h.2 i j k f g x
      simp only [acts, Functor.map_comp, Category.assoc] at hu
      exact hu.symm
    apply (cancel_epi (T.map (B.image k).hom)).mp
    exact step (B.image k).hom

include B in
lemma unique_action {a a' : T.obj X ⟶ X} (e : acts P T a = acts P T a') : a = a' := by
  apply separate B.first X X
  intro j x
  apply joint B
  intro i f
  exact congrFun (congrFun (congrFun (congrFun e i) j) f) x

include B in
lemma action_iff (b : Action P T X) :
    ModuleLaws P T X b ↔ ∃! a : T.obj X ⟶ X, AlgebraLaws T X a ∧ acts P T a = b := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := assembly B h
    have e : acts P T a = b := by
      funext i j f x
      rw [acts, ha, branch_ev B h]
    exact ⟨a,⟨realizeLaws B h e,e⟩,fun _ hu => unique_action B (hu.2.trans e.symm)⟩
  · rintro ⟨a,⟨ha,rfl⟩,_⟩
    exact restrict P ha

include B in
lemma morphism (U V : T.Algebra) (g : U.A ⟶ V.A) :
    T.map g ≫ V.a = U.a ≫ g ↔ ∀ i j f x, acts P T U.a i j f x ≫ g =
      acts P T V.a i j f (x ≫ g) := by
  constructor
  · intro h i j f x
    simp only [acts, Functor.map_comp, Category.assoc, h]
  · intro h
    apply separate B.first U.A V.A
    intro j x
    apply joint B
    intro i f
    have hu := h i j f x
    simp only [acts, Functor.map_comp, Category.assoc] at hu
    exact hu.symm
end
end ProbeProof

open CategoryTheory OMA.S_mo_268367
namespace ProbeProof
noncomputable section
universe w v u
variable {I : Type w} {C : Type u} [Category.{v} C] {P : I → C} {T : CategoryTheory.Monad C}
  {X Y : C}

/-- The transpose of a composite is Kleisli substitution. -/
def transpose (T : CategoryTheory.Monad C) (X : C) (A : T.Algebra) :
    (T.free.obj X ⟶ A) ≃ (X ⟶ A.A) where
  toFun x := T.η.app X ≫ x.f
  invFun f := ⟨T.map f ≫ A.a, by
    change T.map (T.map f ≫ A.a) ≫ A.a = T.μ.app X ≫ T.map f ≫ A.a
    erw [Functor.map_comp, Category.assoc, ← A.assoc, ← Category.assoc (T.map (T.map f)),
      monadMul, Category.assoc]⟩
  left_inv x := by
    apply CategoryTheory.Monad.Algebra.Hom.ext
    change T.map (T.η.app X ≫ x.f) ≫ A.a = x.f
    erw [Functor.map_comp, Category.assoc, x.h]
    change T.map (T.η.app X) ≫ T.μ.app X ≫ x.f = x.f
    erw [← Category.assoc, T.right_unit]
    exact Category.id_comp x.f
  right_inv x := by
    change T.η.app X ≫ T.map x ≫ A.a = x
    rw [← Category.assoc, ← monadUnit, Category.assoc, A.unit, Category.comp_id]

lemma trans_post {A D : T.Algebra} (x : T.free.obj X ⟶ A) (g : A ⟶ D) :
    transpose T X D (x ≫ g) = transpose T X A x ≫ g.f :=
  (Category.assoc _ _ _).symm

lemma trans_pre (u : X ⟶ T.obj Y) (A : T.Algebra) (x : T.free.obj Y ⟶ A) :
    transpose T X A ((transpose T X (T.free.obj Y)).symm u ≫ x) =
      u ≫ T.map (transpose T Y A x) ≫ A.a := by
  erw [trans_post, Equiv.apply_symm_apply]
  have e : T.map (transpose T Y A x) ≫ A.a = x.f :=
    congrArg (fun z : T.free.obj Y ⟶ A => z.f) ((transpose T Y A).symm_apply_apply x)
  rw [e]
  rfl

lemma free_dense (B : Basis P T) : Dense (fun i => T.free.obj (P i)) := by
  intro U V m hm
  change ∀ i j (f : T.free.obj (P i) ⟶ T.free.obj (P j)) (x : T.free.obj (P j) ⟶ U),
    m i (f ≫ x) = f ≫ m j x at hm
  let b : ∀ i, (P i ⟶ U.A) → (P i ⟶ V.A) := fun i x =>
    transpose T (P i) V (m i ((transpose T (P i) U).symm x))
  have equivariant (i j) (f : P i ⟶ T.obj (P j)) (x : P j ⟶ U.A) :
      b i (acts P T U.a i j f x) = acts P T V.a i j f (b j x) := by
    let k := (transpose T (P i) (T.free.obj (P j))).symm f
    let y := (transpose T (P j) U).symm x
    have he : acts P T U.a i j f x = transpose T (P i) U (k ≫ y) := by
      dsimp only [k,y,acts]
      rw [trans_pre, Equiv.apply_symm_apply]
    rw [he]
    change transpose T _ V (m i ((transpose T _ U).symm _)) = _
    rw [Equiv.symm_apply_apply, hm]
    exact trans_pre f V (m j y)
  have hn (i j) (f : P i ⟶ P j) (x : P j ⟶ U.A) :
      b i (f ≫ x) = f ≫ b j x := by
    have e := equivariant i j (f ≫ T.η.app (P j)) x
    rw [(restrict P (T := T) (a := U.a) ⟨U.unit,U.assoc⟩).1,
      (restrict P (T := T) (a := V.a) ⟨V.unit,V.assoc⟩).1] at e
    exact e
  obtain ⟨g,hg,uniq⟩ := B.dense U.A V.A b hn
  change ∀ i (x : P i ⟶ U.A), x ≫ g = b i x at hg
  have he : T.map g ≫ V.a = U.a ≫ g := by
    apply (morphism B U V g).mpr
    intro i j f x
    rw [hg, hg, equivariant]
  let a : U ⟶ V := ⟨g,he⟩
  refine ⟨a, ?_, ?_⟩
  · intro i x
    change x ≫ a = m i x
    apply (transpose T _ V).injective
    rw [trans_post]
    change transpose T (P i) U x ≫ g = _
    rw [hg]
    simp only [b, Equiv.symm_apply_apply]
  · intro a' ha
    apply CategoryTheory.Monad.Algebra.Hom.ext
    change a'.f = g
    apply uniq
    intro i x
    let y := (transpose T (P i) U).symm x
    have hy : y ≫ a' = m i y := ha i y
    have e := congrArg (transpose T (P i) V) hy
    rw [trans_post] at e
    simp only [y, Equiv.apply_symm_apply] at e
    exact e
end
end ProbeProof

open CategoryTheory OMA.S_mo_268367
namespace ProbeProof
noncomputable section
universe w v u
variable {I : Type w} {C : Type u} [Category.{v} C] {P : I → C} {T : CategoryTheory.Monad C}
  {X Y : C}

variable {D : Type u} [Category.{v} D]
lemma single_inj {x y : D} {f g : x ⟶ y} (h : single f = single g) : f = g := by
  simpa [single] using h

lemma recognize {p : Pair D} {x y z : D} {f : x ⟶ y} {g : y ⟶ z}
    (l : left p = single f) (r : right p = single g) :
    p = ⟨x,y,z,f,g⟩ := by
  obtain ⟨a,b,c,u,v⟩ := p
  have h₁ := congrArg Pair.a l
  have h₂ := congrArg Pair.b l
  have h₃ := congrArg Pair.b r
  change a = x at h₁
  change b = y at h₂
  change c = z at h₃
  subst a b c
  rw [show u = f from single_inj l, show v = g from single_inj r]

lemma walk (C D : Type u) [Category.{v} C] [Category.{v} D] : PairTest C D := by
  classical
  intro b hl hr hd
  let F (x : C) := (b (single (𝟙 x))).b
  have ident (x : C) : b (single (𝟙 x)) = single (𝟙 (F x)) := by
    have e := hr (single (𝟙 x))
    have k := hl (single (𝟙 x))
    let p := b (single (𝟙 x))
    change right p = p at e
    change left p = p at k
    have he : right (left p) = p := by rw [k, e]
    exact he.symm
  have split {x y : C} (f : x ⟶ y) : ∃ g : F x ⟶ F y, b (single f) = single g := by
    let p : Pair C := ⟨x,x,y,𝟙 x,f⟩
    have he := congrArg Pair.b (hl p)
    change (b p).b = F x at he
    have hu := congrArg Pair.b (hr p)
    change (b p).c = (b (single f)).b at hu
    have hv : (b (single f)).b = F y := congrArg Pair.a ((hr (single f)).trans (ident y))
    rw [hv] at hu
    refine ⟨eqToHom he.symm ≫ (b p).g ≫ eqToHom hu, ?_⟩
    change b (right p) = _
    rw [← hr]
    generalize b p = q at he hu ⊢
    generalize F x = l at he ⊢
    generalize F y = m at hu ⊢
    subst l m
    simp [right]
  let onArrow {x y : C} (f : x ⟶ y) := (split f).choose
  have spec {x y : C} (f : x ⟶ y) : b (single f) = single (onArrow f) := (split f).choose_spec
  have ht (p : Pair C) :
      b p = ⟨F p.a,F p.b,F p.c,onArrow p.f,onArrow p.g⟩ :=
    recognize ((hl p).trans (spec p.f)) ((hr p).trans (spec p.g))
  let G : C ⥤ D :=
    { obj := F
      map := onArrow
      map_id := fun x => single_inj ((spec (𝟙 x)).symm.trans (ident x))
      map_comp := by
        intro x y z f g
        apply single_inj
        let p : Pair C := ⟨x,y,z,f,g⟩
        calc
          single (onArrow (f ≫ g)) = b (diagonal p) := (spec _).symm
          _ = diagonal (b p) := (hd p).symm
          _ = single (onArrow f ≫ onArrow g) := by rw [ht]; rfl }
  refine ⟨G, fun p => (ht p).symm, ?_⟩
  intro R hR
  refine Functor.hext (fun x => congrArg Pair.b (hR (single (𝟙 x)))) ?_
  intro x y f
  have h : mapPair R (single f) = mapPair G (single f) :=
    (hR _).trans (ht (single f))
  exact (show ∀ (p q : Pair D), p = q → HEq p.f q.f from by
    intro _ _ e
    cases e
    rfl) _ _ h
end
end ProbeProof

open CategoryTheory OMA.S_mo_268367
namespace ProbeProof
noncomputable section
universe w v u t
variable {I : Type w} {C : Type u} [Category.{v} C] {P : I → C} {T : CategoryTheory.Monad C}
  {X Y : C}

/-- Once the weighted free algebras are included, adding further
objects to the full system cannot destroy density. -/
lemma larger (h : Dense P) {J : Type t} (Q : J → C)
    (he : ∀ i, ∃ j, Nonempty (P i ≅ Q j)) : Dense Q := by
  classical
  choose s iso using he
  let e := fun i => Classical.choice (iso i)
  intro X Y b hb
  change ∀ i j (f : Q i ⟶ Q j) (x : Q j ⟶ X), b i (f ≫ x) = f ≫ b j x at hb
  let c : ∀ i, (P i ⟶ X) → (P i ⟶ Y) := fun i x =>
    (e i).hom ≫ b (s i) ((e i).inv ≫ x)
  have hc (i j) (f : P i ⟶ P j) (x : P j ⟶ X) : c i (f ≫ x) = f ≫ c j x := by
    have hm := hb _ _ ((e i).inv ≫ f ≫ (e j).hom) ((e j).inv ≫ x)
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at hm
    simp only [c, hm, Iso.hom_inv_id_assoc]
  obtain ⟨g,hg,hu⟩ := h X Y c hc
  change ∀ i (x : P i ⟶ X), x ≫ g = c i x at hg
  refine ⟨g, ?_, ?_⟩
  · intro j x
    change x ≫ g = b j x
    apply base h
    intro i f
    rw [← Category.assoc, hg]
    simp only [c, ← Category.assoc (e i).inv f, hb (s i) j]
    simp
  · intro g' hg'
    change ∀ j (x : Q j ⟶ X), x ≫ g' = b j x at hg'
    apply hu
    intro i x
    change x ≫ g' = c i x
    simp [c, ← hg']
end
end ProbeProof

theorem OMA.solution : type_of% @OMA.S_mo_268367.main := by
  intro C _
  refine ⟨?_, fun D _ => ProbeProof.walk C D⟩
  intro I P T B
  have d := ProbeProof.free_dense B
  exact ⟨fun X => ProbeProof.action_iff B, ProbeProof.morphism B, d,
    fun _ Q h => ProbeProof.larger d Q h⟩

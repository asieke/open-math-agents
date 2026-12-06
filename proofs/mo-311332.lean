import OMAStatements.S_mo_311332

namespace OMA.S_mo_311332
open CategoryTheory Opposite

universe u

def GRel (P : Presentation.{u}) (n : SimplexCategory) :
    (Σ g : P.G, n ⟶ P.dim g) → (Σ g : P.G, n ⟶ P.dim g) → Prop :=
  fun x y => ∃ (r : P.R) (α : n ⟶ P.arity r),
    x = ⟨P.left r, α ≫ P.lmap r⟩ ∧ y = ⟨P.right r, α ≫ P.rmap r⟩

def GMap (P : Presentation.{u}) {n m : SimplexCategory} (δ : m ⟶ n) :
    Quot (GRel P n) → Quot (GRel P m) :=
  Quot.lift (fun x => Quot.mk (GRel P m) ⟨x.1, δ ≫ x.2⟩) (by
    rintro ⟨g, φ⟩ ⟨g', φ'⟩ ⟨r, α, h1, h2⟩
    apply Quot.sound
    refine ⟨r, δ ≫ α, ?_, ?_⟩
    · cases h1; simp
    · cases h2; simp)

def GSSet (P : Presentation.{u}) : SSet.{u} where
  obj n := Quot (GRel P n.unop)
  map f := TypeCat.ofHom (GMap P f.unop)
  map_id n := by
    ext x
    induction x using Quot.ind with
    | mk x => simp [GMap]
  map_comp f g := by
    ext x
    induction x using Quot.ind with
    | mk x => simp [GMap]

theorem solution_aux : ∀ P : Presentation.{u}, ∃ X : SSet.{u}, ∃ a : Assignment P X, Respects P X a ∧ ∀ (Y : SSet.{u}) (b : Assignment P Y), Respects P Y b → ∃! f : X ⟶ Y, ∀ g, f.app _ (a g) = b g := by
  intro P
  refine ⟨GSSet P, fun g => Quot.mk _ ⟨g, 𝟙 _⟩, ?_, ?_⟩
  · intro r
    show GMap P (P.lmap r) (Quot.mk _ ⟨P.left r, 𝟙 _⟩) = GMap P (P.rmap r) (Quot.mk _ ⟨P.right r, 𝟙 _⟩)
    apply Quot.sound
    exact ⟨r, 𝟙 _, by simp, by simp⟩
  · intro Y b hb
    have key : ∀ (n : SimplexCategory) (x y : Σ g : P.G, n ⟶ P.dim g), GRel P n x y →
        Y.map x.2.op (b x.1) = Y.map y.2.op (b y.1) := by
      rintro n _ _ ⟨r, α, rfl, rfl⟩
      have := hb r
      simp only [Opposite.op_unop] at this ⊢
      rw [op_comp, op_comp, Y.map_comp, Y.map_comp]
      exact congrArg (Y.map α.op) this
    let F : ∀ n : (SimplexCategory)ᵒᵖ, (GSSet P).obj n → Y.obj n := fun n =>
      Quot.lift (fun x => Y.map x.2.op (b x.1)) (key n.unop)
    have hF : ∀ n (x : Σ g : P.G, n.unop ⟶ P.dim g), F n (Quot.mk _ x) = Y.map x.2.op (b x.1) :=
      fun _ _ => rfl
    refine ⟨⟨fun n => TypeCat.ofHom (F n), ?_⟩, ?_, ?_⟩
    · intro n m δ
      ext x
      induction x using Quot.ind with
      | mk x =>
        obtain ⟨g, φ⟩ := x
        show F m (GMap P δ.unop (Quot.mk _ ⟨g, φ⟩)) = Y.map δ (F n (Quot.mk _ ⟨g, φ⟩))
        simp only [GMap, Quot.lift_mk, hF]
        rw [op_comp, Y.map_comp]
        rfl
    · intro g
      show F _ (Quot.mk _ ⟨g, 𝟙 _⟩) = b g
      rw [hF]
      simp
    · intro f' hf'
      ext n x
      induction x using Quot.ind with
      | mk x =>
        obtain ⟨g, φ⟩ := x
        have h1 : (Quot.mk _ ⟨g, φ⟩ : (GSSet P).obj n) = (GSSet P).map φ.op (Quot.mk _ ⟨g, 𝟙 _⟩) := by
          show _ = GMap P φ (Quot.mk _ ⟨g, 𝟙 _⟩)
          simp [GMap]
        have h2 := ConcreteCategory.congr_hom (f'.naturality φ.op) (Quot.mk _ ⟨g, 𝟙 _⟩)
        have h3 := hf' g
        have h4 : (f'.app n) (Quot.mk _ ⟨g, φ⟩) = Y.map φ.op (b g) := by
          rw [h1]
          refine Eq.trans h2 ?_
          exact congrArg (Y.map φ.op) h3
        exact h4.trans (hF n ⟨g, φ⟩).symm
end OMA.S_mo_311332

theorem OMA.solution : type_of% @OMA.S_mo_311332.main := by
  exact OMA.S_mo_311332.solution_aux

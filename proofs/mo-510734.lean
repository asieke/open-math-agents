import OMAStatements.S_mo_510734

open CategoryTheory

namespace OMA.P510734

universe u

/-- Fully faithful implies monic unit (Mathlib: the unit is an iso); monic unit implies
faithful, by naturality of the unit applied to a corepresentable functor. -/
lemma part1 {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    (F.Full ∧ F.Faithful → OMA.S_mo_510734.HasMonicUnit F) ∧
      (OMA.S_mo_510734.HasMonicUnit F → F.Faithful) := by
  refine ⟨fun ⟨h1, h2⟩ X c => inferInstance, fun h => ⟨fun {a b} f g hfg => ?_⟩⟩
  have hm := h (coyoneda.obj (Opposite.op a)) b
  rw [mono_iff_injective] at hm
  apply hm
  have e1 := (F.lanUnit.app (coyoneda.obj (Opposite.op a))).naturality_apply f (𝟙 a)
  have e2 := (F.lanUnit.app (coyoneda.obj (Opposite.op a))).naturality_apply g (𝟙 a)
  simp at e1 e2
  rw [e1, e2]
  simp [hfg]

/-! Monic unit but not full: the point into a one-object category with nontrivial
endomorphisms. The unit is split by the map induced from a constant functor. -/

abbrev C2 := Discrete PUnit.{1}
abbrev D2 := SingleObj ℕ

def F2 : C2 ⥤ D2 := (Functor.const _).obj (SingleObj.star ℕ)

lemma part2 : OMA.S_mo_510734.HasMonicUnit F2 ∧ ¬ F2.Full := by
  refine ⟨fun X c => ?_, fun h => ?_⟩
  · obtain ⟨⟨⟩⟩ := c
    let β : X ⟶ F2 ⋙ (Functor.const D2).obj (X.obj (⟨⟨⟩⟩ : C2)) :=
      { app := fun c' => 𝟙 _
        naturality := fun a b f => by
          obtain ⟨⟨⟩⟩ := a
          obtain ⟨⟨⟩⟩ := b
          have : f = 𝟙 _ := Subsingleton.elim _ _
          subst this
          simp }
    have hfac := Functor.descOfIsLeftKanExtension_fac_app _ (F2.lanUnit.app X) _ β (⟨⟨⟩⟩ : C2)
    refine ⟨fun {Z} u v huv => ?_⟩
    have := congrArg (· ≫ (Functor.descOfIsLeftKanExtension _ (F2.lanUnit.app X) _ β).app
      (F2.obj (⟨⟨⟩⟩ : C2))) huv
    simp only [Category.assoc, hfac] at this
    simpa [β] using this
  · obtain ⟨f, hf⟩ := h.map_surjective (X := ⟨⟨⟩⟩) (Y := ⟨⟨⟩⟩) (0 : ℕ)
    have : f = 𝟙 _ := Subsingleton.elim _ _
    subst this
    simp [F2] at hf

/-! Faithful but unit not monic: the W-shaped poset `p, q < c, s` mapped onto `0 < 1`
with `p, q ↦ 0` and `c, s ↦ 1`. -/

inductive WObj : Type
  | p | q | c | s

def WObj.idx : WObj → Fin 4
  | .p => 0
  | .q => 1
  | .c => 2
  | .s => 3

def WObj.top : WObj → Bool
  | .p => false
  | .q => false
  | .c => true
  | .s => true

def wle (a b : WObj) : Bool := decide (a.idx = b.idx) || (!a.top && b.top)

instance : Preorder WObj where
  le a b := wle a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b d := by cases a <;> cases b <;> cases d <;> simp [wle, WObj.top, WObj.idx]

def wf : WObj → Fin 2
  | .p => 0
  | .q => 0
  | .c => 1
  | .s => 1

lemma wf_mono : Monotone wf := by
  intro a b h
  change wle a b = true at h
  cases a <;> cases b <;> simp_all [wle, WObj.top, WObj.idx, wf]

def F3 : WObj ⥤ Fin 2 := wf_mono.functor

def X3 : WObj ⥤ Type where
  obj _ := Bool
  map {a b} _ := TypeCat.ofHom (fun z => if a.idx = b.idx then z else
    (decide (a.idx = 1) && decide (b.idx = 2)))
  map_id a := by ext z; simp
  map_comp {a b d} f g := by
    have h1 : wle a b = true := leOfHom f
    have h2 : wle b d = true := leOfHom g
    ext z
    cases a <;> cases b <;> cases d <;> simp_all [wle, WObj.top, WObj.idx]

lemma part3 : F3.Faithful ∧ ¬ OMA.S_mo_510734.HasMonicUnit F3 := by
  refine ⟨⟨fun {a b} f g _ => Subsingleton.elim _ _⟩, fun h => ?_⟩
  have hm := h X3 WObj.c
  rw [mono_iff_injective] at hm
  have key : ((F3.lanUnit.app X3).app WObj.c) false =
      ((F3.lanUnit.app X3).app WObj.c) true := by
    have hpc : WObj.p ⟶ WObj.c := homOfLE (show wle WObj.p WObj.c = true from rfl)
    have hqc : WObj.q ⟶ WObj.c := homOfLE (show wle WObj.q WObj.c = true from rfl)
    have hps : WObj.p ⟶ WObj.s := homOfLE (show wle WObj.p WObj.s = true from rfl)
    have hqs : WObj.q ⟶ WObj.s := homOfLE (show wle WObj.q WObj.s = true from rfl)
    have e1 : (F3.lanUnit.app X3).app WObj.c (X3.map hpc false) =
        (F3.lan.obj X3).map (F3.map hpc) ((F3.lanUnit.app X3).app WObj.p false) :=
      (F3.lanUnit.app X3).naturality_apply hpc false
    have e2 : (F3.lanUnit.app X3).app WObj.c (X3.map hqc false) =
        (F3.lan.obj X3).map (F3.map hqc) ((F3.lanUnit.app X3).app WObj.q false) :=
      (F3.lanUnit.app X3).naturality_apply hqc false
    have e3 : (F3.lanUnit.app X3).app WObj.s (X3.map hps false) =
        (F3.lan.obj X3).map (F3.map hps) ((F3.lanUnit.app X3).app WObj.p false) :=
      (F3.lanUnit.app X3).naturality_apply hps false
    have e4 : (F3.lanUnit.app X3).app WObj.s (X3.map hqs false) =
        (F3.lan.obj X3).map (F3.map hqs) ((F3.lanUnit.app X3).app WObj.q false) :=
      (F3.lanUnit.app X3).naturality_apply hqs false
    have x1 : X3.map hpc false = false := rfl
    have x2 : X3.map hqc false = true := rfl
    have x3 : X3.map hps false = false := rfl
    have x4 : X3.map hqs false = false := rfl
    rw [x1] at e1
    rw [x2] at e2
    rw [x3] at e3
    rw [x4] at e4
    rw [e1, e2]
    exact e3.symm.trans e4
  exact Bool.false_ne_true (hm key)

end OMA.P510734

theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  exact ⟨fun {C D} _ _ F => OMA.P510734.part1 F,
    ⟨OMA.P510734.C2, OMA.P510734.D2, inferInstance, inferInstance, OMA.P510734.F2,
      OMA.P510734.part2⟩,
    ⟨OMA.P510734.WObj, Fin 2, inferInstance, inferInstance, OMA.P510734.F3,
      OMA.P510734.part3⟩⟩

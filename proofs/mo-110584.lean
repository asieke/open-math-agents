import OMAStatements.S_mo_110584
import Mathlib

namespace OMA.S_mo_110584.Pf
open CategoryTheory OMA.S_mo_110584

universe u v

section
variable {C : Type u} [Category.{v} C] {G X Y P A : C} [∀ U : C, Group (U ⟶ G)]

/-- descend an `a`-invariant map along `q` -/
lemma desc_ok (a : Act G X) (b : Act G Y) (p : P ⟶ X) (q : P ⟶ Y) (L R : Act G P)
    (cq : cover q)
    (left : ∀ {U : C} g (t : U ⟶ P), L.act g t ≫ p = a.act g (t ≫ p))
    (right : ∀ {U : C} g (t : U ⟶ P), R.act g t ≫ q = b.act g (t ≫ q))
    (overP : ∀ {U : C} (s t : U ⟶ P), s ≫ p = t ≫ p ↔ ∃! h, R.act h s = t)
    (overQ : ∀ {U : C} (s t : U ⟶ P), s ≫ q = t ≫ q ↔ ∃! g, L.act g s = t)
    (freeR : ∀ {U : C} (t : U ⟶ P), Function.Injective (fun g => R.act g t))
    (f : X ⟶ A) (hf : invariant a f) :
    ∃ φ : Y ⟶ A, q ≫ φ = p ≫ f ∧ invariant b φ := by
  have : EffectiveEpi q := cq.1
  have hR : ∀ {U : C} (h : U ⟶ G) (t : U ⟶ P), R.act h t ≫ p = t ≫ p := by
    intro U h t
    exact ((overP t (R.act h t)).2 ⟨h, rfl, fun h' hh => freeR t hh⟩).symm
  have hdesc : ∀ {Z : C} (g₁ g₂ : Z ⟶ P), g₁ ≫ q = g₂ ≫ q → g₁ ≫ (p ≫ f) = g₂ ≫ (p ≫ f) := by
    intro Z g₁ g₂ hg
    obtain ⟨g, hg, -⟩ := (overQ g₁ g₂).1 hg
    rw [← hg]
    simp only [← Category.assoc]
    rw [left, hf]
  obtain ⟨φ, hfac⟩ : ∃ φ : Y ⟶ A, q ≫ φ = p ≫ f := ⟨_, EffectiveEpi.fac q (p ≫ f) hdesc⟩
  refine ⟨φ, hfac, ?_⟩
  intro U h y
  obtain ⟨V, f', hepi, t, ht⟩ := cq.2 y
  have e1 : f' ≫ b.act h y = R.act (f' ≫ h) t ≫ q := by rw [b.nat, ← ht, right]
  rw [← cancel_epi f']
  calc f' ≫ b.act h y ≫ φ = (f' ≫ b.act h y) ≫ φ := (Category.assoc _ _ _).symm
    _ = (R.act (f' ≫ h) t ≫ q) ≫ φ := by rw [e1]
    _ = R.act (f' ≫ h) t ≫ p ≫ f := by rw [Category.assoc, hfac]
    _ = t ≫ p ≫ f := by rw [← Category.assoc, hR, Category.assoc]
    _ = (t ≫ q) ≫ φ := by rw [Category.assoc, hfac]
    _ = f' ≫ y ≫ φ := by rw [ht, Category.assoc]

end

end OMA.S_mo_110584.Pf

open CategoryTheory OMA.S_mo_110584 OMA.S_mo_110584.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_110584.main := by
  intro C _ G X Y P _ _ a b p q L R hB
  have : EffectiveEpi p := hB.cp.1
  have : EffectiveEpi q := hB.cq.1
  refine ⟨?_, ?_⟩
  · intro A _ pull hpull
    have cadd : ∀ {U V : C} (e : U ⟶ V) (f g : V ⟶ A), e ≫ (f + g) = e ≫ f + e ≫ g := by
      intro U V e f g; rw [← hpull, map_add, hpull, hpull]
    have cmul : ∀ {U V : C} (e : U ⟶ V) (f g : V ⟶ A), e ≫ (f * g) = (e ≫ f) * (e ≫ g) := by
      intro U V e f g; rw [← hpull, map_mul, hpull, hpull]
    have cneg : ∀ {U V : C} (e : U ⟶ V) (f : V ⟶ A), e ≫ (-f) = -(e ≫ f) := by
      intro U V e f; rw [← hpull, map_neg, hpull]
    have cone : ∀ {U V : C} (e : U ⟶ V), e ≫ (1 : V ⟶ A) = 1 := by
      intro U V e; rw [← hpull, map_one]
    have czero : ∀ {U V : C} (e : U ⟶ V), e ≫ (0 : V ⟶ A) = 0 := by
      intro U V e; rw [← hpull, map_zero]
    let mkS : ∀ {Z : C} (c : Act G Z), Subring (Z ⟶ A) := fun {Z} c =>
      { carrier := {f | invariant c f}
        mul_mem' := fun {f g} hf hg => by
          have hf' : invariant c f := hf
          have hg' : invariant c g := hg
          show invariant c (f * g)
          intro U g' x; rw [cmul, cmul, hf', hg']
        one_mem' := by
          show invariant c 1
          intro U g' x; rw [cone, cone]
        add_mem' := fun {f g} hf hg => by
          have hf' : invariant c f := hf
          have hg' : invariant c g := hg
          show invariant c (f + g)
          intro U g' x; rw [cadd, cadd, hf', hg']
        zero_mem' := by
          show invariant c 0
          intro U g' x; rw [czero, czero]
        neg_mem' := fun {f} hf => by
          have hf' : invariant c f := hf
          show invariant c (-f)
          intro U g' x; rw [cneg, cneg, hf'] }
    have dXY := fun (f : X ⟶ A) (hf : invariant a f) =>
      desc_ok a b p q L R hB.cq hB.left hB.right hB.overP hB.overQ hB.freeR f @hf
    have dYX := fun (f : Y ⟶ A) (hf : invariant b f) =>
      desc_ok b a q p R L hB.cp hB.right hB.left hB.overQ hB.overP hB.freeL f @hf
    have ia : ∀ f : mkS a, invariant a f.1 := fun f => f.2
    have ib : ∀ f : mkS b, invariant b f.1 := fun f => f.2
    let φ : mkS a → mkS b := fun f => ⟨Classical.choose (dXY f.1 (ia f)),
      (Classical.choose_spec (dXY f.1 (ia f))).2⟩
    let ψ : mkS b → mkS a := fun f => ⟨Classical.choose (dYX f.1 (ib f)),
      (Classical.choose_spec (dYX f.1 (ib f))).2⟩
    have hφ : ∀ f : mkS a, q ≫ (φ f).1 = p ≫ f.1 := fun f =>
      (Classical.choose_spec (dXY f.1 (ia f))).1
    have hψ : ∀ f : mkS b, p ≫ (ψ f).1 = q ≫ f.1 := fun f =>
      (Classical.choose_spec (dYX f.1 (ib f))).1
    refine ⟨mkS a, mkS b, fun f => Iff.rfl, fun f => Iff.rfl,
      { toFun := φ, invFun := ψ,
        left_inv := fun f => Subtype.ext ((cancel_epi p).1 (by rw [hψ, hφ])),
        right_inv := fun f => Subtype.ext ((cancel_epi q).1 (by rw [hφ, hψ])),
        map_mul' := fun f g => Subtype.ext ((cancel_epi q).1 (by
          simp only [Subring.coe_mul]; rw [hφ, cmul, Subring.coe_mul, cmul, hφ, hφ])),
        map_add' := fun f g => Subtype.ext ((cancel_epi q).1 (by
          simp only [Subring.coe_add]; rw [hφ, cadd, Subring.coe_add, cadd, hφ, hφ])) },
      fun f => (hφ f).symm⟩
  · intro U t
    refine ⟨fun g => ?_, fun h => ?_, fun g h i j h1 h2 => ?_, fun {V} e g h hm => ?_⟩
    · rw [← hB.left, hB.overP]
      refine existsUnique_congr (fun h => ?_)
      unfold matchAt
      rw [hB.comm]
    · rw [← hB.right, hB.overQ]
      exact Iff.rfl
    · unfold matchAt at *
      rw [L.mul, R.mul, hB.comm i h, h2, h1]
    · unfold matchAt at *
      rw [← R.nat, ← L.nat, hm]

import OMAStatements.S_mo_510404
import Mathlib

/-!
# Transpose, restrict, then apply the Kan property

Proof by @asieke with GPT-6.3 Astra. Question by Lorenzo Riva
at https://mathoverflow.net/questions/510404.

There is no need to describe the internal mapping spaces of the
weighted colimit. Test the comparison on functors OUT of it.
The cotensor adjunction interchanges the two coherent ends, so
restriction is invertible by the extension hypothesis on Fg.
In particular the comparison L is an equivalence. Thus the
representable-weight formula for Kan extension along L holds
for every K, including the one in the question.
-/

namespace WeightTransport
open OMA.S_mo_510404 CategoryTheory

universe a b c d e p q r s w

section
variable {E : Type e} {E' : Type d} [Category.{w} E] [Category.{s} E']
  {M : Type r} {M' : Type q} {ρ : M → M'}
  {D : Ends E M} {D' : Ends E' M'}

def curry (D : Ends E M) : D.Cone ≃ M where
  toFun f := D.read (f ≫ D.transpose.hom)
  invFun x := D.read.symm x ≫ D.transpose.inv
  left_inv := by intro f; simp
  right_inv := by intro f; simp

theorem natural (u : Ends.Restrict D D' ρ) (f : D.Cone) :
    curry D' (Ends.restrict u f) = ρ (curry D f) := by
  change D'.read ((u.unit.hom ≫ u.U.map f ≫ u.weight.hom) ≫ D'.transpose.hom) =
    ρ (D.read (f ≫ D.transpose.hom))
  rw [← u.read_map, u.U.map_comp]
  simp only [Category.assoc,u.square]

theorem invert (u : Ends.Restrict D D' ρ) (h : Function.Bijective ρ) :
    Function.Bijective (Ends.restrict u) := by
  have eq : Ends.restrict u = (curry D').symm ∘ ρ ∘ curry D := by
    funext f
    simp only [Function.comp_apply, ← natural u, Equiv.symm_apply_apply]
  rw [eq]
  exact (curry D').symm.bijective.comp (h.comp (curry D).bijective)
end

section
variable {A : Type a} {B : Type b} {C : Type c}
  [Category.{p} A] [Category.{q} B] [Category.{r} C]
  {E : Type e} {E' : Type d} [Category.{w} E] [Category.{s} E']
  {U V : C} {L : U ⟶ V} {R : B ⥤ A} {X : B}

theorem test (k : LeftExtension R X) (c : Comparison R X E E' L)
    (T : C) : Function.Bijective (fun f : V ⟶ T => L ≫ f) := by
  have eq : (fun f : V ⟶ T => L ≫ f) =
      (c.smallUP T).symm ∘ Ends.restrict (c.change T) ∘ c.bigUP T := by
    funext f
    simp only [Function.comp_apply,← c.inclusions, Equiv.symm_apply_apply]
  rw [eq]
  exact (c.smallUP T).symm.bijective.comp
    ((invert (c.change T) (k (c.cotensor T))).comp (c.bigUP T).bijective)

theorem detect (h : ∀ T : C, Function.Bijective (fun f : V ⟶ T => L ≫ f)) :
    IsIso L := by
  obtain ⟨g,hg⟩ := (h U).2 (𝟙 U)
  change L ≫ g = 𝟙 U at hg
  refine ⟨g,hg,(h V).1 ?_⟩
  change L ≫ g ≫ L = L ≫ 𝟙 V
  rw [← Category.assoc, hg,Category.id_comp,Category.comp_id]

/-- Restriction on coherent presheaves along an equivalence has
restriction along an inverse as a quasi-inverse. -/
theorem point (S : Presheaves C) [IsIso L] : Pointwise S L := by
  obtain ⟨e⟩ := S.comp (inv L) L
  obtain ⟨f⟩ := S.comp L (inv L)
  rw [IsIso.inv_hom_id] at e
  rw [IsIso.hom_inv_id] at f
  obtain ⟨e₀⟩ := S.identity V
  obtain ⟨f₀⟩ := S.identity U
  let eqv := CategoryTheory.Equivalence.mk (S.res L) (S.res (inv L))
    (e₀.symm ≪≫ e) (f.symm ≪≫ f₀)
  intro W H D yon
  exact (eqv.fullyFaithfulFunctor.map_bijective W H).comp yon.bijective

end
end WeightTransport

theorem OMA.solution : type_of% @OMA.S_mo_510404.main := by
  intro A B C ca cb cc E E' ce ce' R X U V L h c
  have i := WeightTransport.detect (WeightTransport.test h c)
  exact ⟨i, fun S => WeightTransport.point S⟩

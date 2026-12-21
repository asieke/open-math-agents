import OMAStatements.S_mo_371697
import Mathlib

open CategoryTheory DualNumber OMA.S_mo_371697

namespace OMA.P_mo_371697

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

lemma compare_surj (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) :
    Function.Surjective (compare f) := by
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨k, hk⟩ := hf b.snd
  refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr k, ?_⟩
  apply Subtype.ext
  have hab' : f a = b.fst := hab
  show ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr k : A[ε]).fst,
      dual f (TrivSqZeroExt.inl a + TrivSqZeroExt.inr k)) = (a, b)
  refine Prod.ext (by simp) ?_
  refine TrivSqZeroExt.ext ?_ ?_
  · show f ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr k : A[ε]).fst) = b.fst
    simp [hab']
  · show f ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr k : A[ε]).snd) = b.snd
    simp [hk]

lemma compare_sqzero (f : A →ₐ[ℂ] B) (x y : A[ε]) (hx : compare f x = 0)
    (hy : compare f y = 0) : x * y = 0 := by
  have hx1 : x.fst = 0 := congrArg (fun z => z.1.1) hx
  have hy1 : y.fst = 0 := congrArg (fun z => z.1.1) hy
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hx1]
  · simp [hx1, hy1]

end OMA.P_mo_371697

open OMA.P_mo_371697

theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  refine ⟨compare_surj f hf, ?_⟩
  intro F hF U V r s q c hglue x HA HB restrict classA classB hcl hinv hres h
  obtain ⟨z, i, rfl⟩ := hcl h
  obtain ⟨p, a, b, hab⟩ := hglue x z i
  obtain ⟨d, ⟨e⟩⟩ := hF (joint f) (compare f) (compare_surj f hf) (compare_sqzero f) p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [hres]
  apply hinv _ _ _ _ (V.mapIso e ≪≫ b)
  rw [Functor.mapIso_trans, Iso.trans_assoc, hab]
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_trans, Iso.app_hom]
  have hn := c.hom.naturality e.hom
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc]

import OMAStatements.S_mo_135135

open CategoryTheory Limits

namespace OMA.S_mo_135135

lemma isIso_colimit_ι_const {J : Type} [SmallCategory J] [IsConnected J] (A : Type)
    (j : J) : IsIso (colimit.ι ((Functor.const J).obj A) j) := by
  have h := (colimit.isColimit ((Functor.const J).obj A)).comp_coconePointUniqueUpToIso_hom
    (isColimitConstCocone J A) j
  have h2 : colimit.ι ((Functor.const J).obj A) j =
      ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone J A)).inv :=
    (Iso.comp_hom_eq_id _).mp h
  rw [h2]; exact Iso.isIso_inv _

lemma conn (Y : Shapeᵒᵖ) : IsConnected (CostructuredArrow inclusion.op Y) := by
  let j0 : CostructuredArrow inclusion.op Y :=
    CostructuredArrow.mk (Y := Opposite.op (SimplexCategory.mk 0))
      (show Opposite.op (inclusion.obj (SimplexCategory.mk 0)) ⟶ Y from
        Quiver.Hom.op (show Y.unop ⟶ inclusion.obj (SimplexCategory.mk 0) from fun _ => 0))
  refine isConnected_of_isInitial _ (x := j0) ?_
  refine IsInitial.ofUniqueHom (fun j => CostructuredArrow.homMk
    (Quiver.Hom.op (SimplexCategory.const _ _ 0)) ?_) ?_
  · apply Quiver.Hom.unop_inj
    funext x
    exact Subsingleton.elim (α := Fin 1) _ _
  · intro j m
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    ext x
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

end OMA.S_mo_135135

open OMA.S_mo_135135

theorem OMA.solution : type_of% @OMA.S_mo_135135.main := by
  intro A
  rw [CategoryTheory.Functor.lanAdjunction_unit]
  refine @CategoryTheory.NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  have h := Functor.leftKanExtensionUnit_leftKanExtensionObjIsoColimit_hom inclusion.op
    ((Functor.const _).obj A) X
  have h2 := (Iso.eq_comp_inv _).mpr h
  have := conn (inclusion.op.obj X)
  have h3 := isIso_colimit_ι_const (J := CostructuredArrow inclusion.op (inclusion.op.obj X)) A
    (CostructuredArrow.mk (𝟙 _))
  change IsIso ((inclusion.op.leftKanExtensionUnit ((Functor.const _).obj A)).app X)
  rw [h2]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 _

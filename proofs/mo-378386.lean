import OMAStatements.S_mo_378386

namespace OMA.S_mo_378386

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directionalOperators :
    ∃ L : E →ₗ[ℝ] Module.End ℝ (smoothFunctions E),
      (∀ v f x, ((L v) f).val x = fderiv ℝ f.val x v) ∧
      (∀ v w, Commute (L v) (L w)) := by
  have smooth (f : smoothFunctions E) : ContDiff ℝ ∞ f.val := f.property
  have smoothDeriv (f : smoothFunctions E) : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
    (smooth f).fderiv_right (by simp)
  have diff (f : smoothFunctions E) : Differentiable ℝ f.val :=
    (smooth f).differentiable (by simp)
  let op (v : E) : Module.End ℝ (smoothFunctions E) :=
    { toFun := fun f => ⟨fun x => fderiv ℝ f.val x v, (smoothDeriv f).clm_apply contDiff_const⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        change fderiv ℝ (f.val + g.val) x v = fderiv ℝ f.val x v + fderiv ℝ g.val x v
        rw [fderiv_add (diff f x) (diff g x)]
        rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        change fderiv ℝ (c • f.val) x v = c • fderiv ℝ f.val x v
        rw [fderiv_const_smul (diff f x)]
        rfl }
  let L : E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) :=
    { toFun := op
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext x
        change fderiv ℝ f.val x (v + w) = fderiv ℝ f.val x v + fderiv ℝ f.val x w
        exact map_add (fderiv ℝ f.val x) v w
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext x
        change fderiv ℝ f.val x (c • v) = c • fderiv ℝ f.val x v
        exact map_smul (fderiv ℝ f.val x) c v }
  refine ⟨L, fun _ _ _ => rfl, ?_⟩
  intro v w
  change op v * op w = op w * op v
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  have h (u z : E) :
      fderiv ℝ (fun y => fderiv ℝ f.val y z) x u = fderiv ℝ (fderiv ℝ f.val) x u z := by
    rw [fderiv_clm_apply ((smoothDeriv f).differentiable (by simp) x) (differentiableAt_const z)]
    simp
  rw [h v w, h w v]
  have hf₂ : ContDiffAt ℝ 2 f.val x := contDiffAt_infty.mp (smooth f).contDiffAt 2
  exact hf₂.isSymmSndFDerivAt (by simp) v w

end OMA.S_mo_378386

open OMA.S_mo_378386

theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sectionMap _
  obtain ⟨P, hval, hcomm⟩ := directionalOperators (E := E)
  let L : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) := P.comp sectionMap
  let T := TensorAlgebra.lift ℝ L
  have hrel : TensorAlgebra.symRingCon ℝ (E ⧸ F) ≤ RingCon.ker T.toRingHom := by
    rw [TensorAlgebra.symRingCon, RingCon.ringConGen_le]
    intro a b hab
    cases hab with
    | mul_comm v w =>
      rw [RingCon.ker_apply]
      change T (TensorAlgebra.ι ℝ v * TensorAlgebra.ι ℝ w) =
        T (TensorAlgebra.ι ℝ w * TensorAlgebra.ι ℝ v)
      simp only [T, map_mul, TensorAlgebra.lift_ι_apply, L, LinearMap.comp_apply]
      exact hcomm (sectionMap v) (sectionMap w)
  let D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E) :=
    (TensorAlgebra.symRingCon ℝ (E ⧸ F)).liftₐ T hrel
  have hD (v : E ⧸ F) : D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = L v := by
    change (TensorAlgebra.symRingCon ℝ (E ⧸ F)).liftₐ T hrel (TensorAlgebra.ι ℝ v) = L v
    rw [RingCon.liftₐ_mk]
    exact TensorAlgebra.lift_ι_apply L v
  have hspec (v : E ⧸ F) (f : smoothFunctions E) (x : E) :
      ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x = fderiv ℝ f.val x (sectionMap v) := by
    rw [hD]
    exact hval (sectionMap v) f x
  refine ⟨D, hspec, ?_⟩
  intro D' hD'
  apply AlgHom.ext
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => rw [D'.commutes, D.commutes]
  | ι v =>
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact (hD' v f x).trans (hspec v f x).symm
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

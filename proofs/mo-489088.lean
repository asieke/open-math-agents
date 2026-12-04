import OMAStatements.S_mo_489088

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hadj a _
  constructor
  · intro x hx
    have hpair (y : Q) :
        inner A (D ⟨a • (x : E), hx⟩) (y : E) = inner A (a • D x) (y : E) := by
      calc
        inner A (D ⟨a • (x : E), hx⟩) (y : E) =
            inner A (a • (x : E)) (Dadj y) := hadj _ y
        _ = inner A (x : E) (Dadj y) * star a := CStarModule.inner_op_smul_left
        _ = inner A (D x) (y : E) * star a := by rw [hadj x y]
        _ = inner A (a • D x) (y : E) := CStarModule.inner_op_smul_left.symm
    let difference := D ⟨a • (x : E), hx⟩ - a • D x
    have hcontinuous : Continuous (fun y : E => inner A difference y) :=
      (CStarModule.innerSL (A := A) difference).continuous
    have hself : inner A difference difference = 0 :=
      hQ.denseRange_val.induction_on (p := fun y => inner A difference y = 0)
        difference (isClosed_eq hcontinuous continuous_const)
        (fun y => by simp only [difference, CStarModule.inner_sub_left, hpair y, sub_self])
    exact sub_eq_zero.mp ((CStarModule.inner_self (A := A)).mp hself)
  · intro L
    let action := (L a).toLinearMap
    let domain := P.comap action ⊓ P
    let intoDomain : domain →ₗ[ℂ] P := Submodule.inclusion inf_le_right
    let restrictedAction : domain →ₗ[ℂ] P :=
      (action.domRestrict domain).codRestrict P fun x => x.property.1
    let commutator := D.comp restrictedAction - action.comp (D.comp intoDomain)
    refine ⟨commutator, fun x => rfl, ?_⟩
    intro C hC
    exact LinearMap.ext fun x => hC x

import OMAStatements.S_mo_348002

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace OMA.Mo348002

theorem constantCoeff_killCompl {σ τ R : Type*} [CommRing R]
    (e : σ ↪ τ) (p : MvPowerSeries τ R) :
    constantCoeff (killCompl e p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_killCompl, Finsupp.embDomain_zero]

theorem hasSubst_killCompl_X {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ) :
    HasSubst (fun i => killCompl e (X i : MvPowerSeries τ R)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_killCompl, constantCoeff_X]

theorem killCompl_eq_subst {σ τ R : Type*} [Finite τ] [CommRing R]
    (e : σ ↪ τ) (p : MvPowerSeries τ R) :
    killCompl e p = subst (fun i => killCompl e (X i : MvPowerSeries τ R)) p := by
  let : UniformSpace R := ⊥
  let : ContinuousSMul R (MvPowerSeries σ R) := DiscreteTopology.instContinuousSMul R _
  have hcont : Continuous (killCompl (R := R) e) :=
    continuous_pi fun n => WithPiTopology.continuous_coeff R (Finsupp.embDomain e n)
  have hs := hasSubst_killCompl_X (R := R) e
  calc
    killCompl e p = aeval (HasEval.X.map hcont) p :=
      (DFunLike.congr_fun (aeval_unique hcont) p).symm
    _ = substAlgHom hs p := (congrFun (substAlgHom_eq_aeval hs) p).symm
    _ = _ := substAlgHom_apply hs p

end OMA.Mo348002

open OMA.Mo348002

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf hsys
  dsimp only
  let specializedX := fun i => killCompl e (X i : MvPowerSeries τ R)
  let reducedF := fun i => killCompl e (f (e i))
  let : Finite σ := Finite.of_injective e e.injective
  have hvars : HasSubst specializedX := hasSubst_killCompl_X e
  have hred : HasSubst reducedF :=
    hasSubst_of_constantCoeff_zero fun i => by
      change constantCoeff (killCompl e (f (e i))) = 0
      rw [constantCoeff_killCompl, hf]
  have hsubst : HasSubst f := hasSubst_of_constantCoeff_zero hf
  have hcomponents (i : τ) : subst specializedX (f i) = subst reducedF (specializedX i) := by
    rw [← killCompl_eq_subst e (f i)]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      change reducedF j = subst reducedF (killCompl e (X (e j)))
      rw [killCompl_X, subst_X hred]
    · have hx : specializedX i = 0 := killCompl_X_eq_zero hi
      rw [hx, ← substAlgHom_apply hred, map_zero, hsys i, map_mul]
      change specializedX i * killCompl e (subst f (g i)) = 0
      rw [hx, zero_mul]
  have hspecialize (p : MvPowerSeries τ R) :
      killCompl e (subst f p) = subst reducedF (killCompl e p) := by
    rw [killCompl_eq_subst e (subst f p), killCompl_eq_subst e p]
    change subst specializedX (subst f p) = subst reducedF (subst specializedX p)
    rw [subst_comp_subst_apply hsubst hvars, subst_comp_subst_apply hvars hred, funext hcomponents]
  constructor
  · intro i
    change killCompl e (f (e i)) = X i * subst reducedF (killCompl e (g (e i)))
    calc
      killCompl e (f (e i)) = X i * killCompl e (subst f (g (e i))) := by
        rw [hsys (e i), map_mul, killCompl_X]
      _ = _ := by rw [hspecialize]
  · rw [← coeff_killCompl (e := e) (subst f h) n, hspecialize]

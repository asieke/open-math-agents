import OMAStatements.S_mo_23448
import Mathlib

open CategoryTheory HomologicalComplex TensorProduct OMA.S_mo_23448

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  refine ⟨fun S T h h' φ n => ?_, fun A L _ _ _ _ _ _ _ _ => ?_⟩
  · have nat : connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ connection h' n :=
      HomologySequence.δ_naturality φ h h' n (n+1) rfl
    refine ⟨nat, fun x y hxy hx => ?_⟩
    rw [← hxy]
    have := ConcreteCategory.congr_hom nat x
    simp only [ConcreteCategory.comp_apply] at this
    rw [hx, map_zero] at this
    exact this.symm
  · have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, fun a => ?_⟩
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

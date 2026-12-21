import OMAStatements.S_mo_215710
import Mathlib

open OMA.S_mo_215710 in
theorem OMA.solution : type_of% @OMA.S_mo_215710.main := by
  intro N H _ _ u hu
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_, fun v => ?_⟩
  · simp only [pearsonCorr, real_inner_comm, mul_comm]
  · have h := norm_ne_zero_iff.mpr (hu i)
    simp only [pearsonCorr, real_inner_self_eq_norm_mul_norm]
    exact div_self (mul_ne_zero h h)
  · exact abs_real_inner_div_norm_mul_norm_le_one _ _
  · have key : ∑ i : Fin N, ∑ j : Fin N, v i * pearsonCorr u i j * v j =
        inner ℝ (∑ i, (v i / ‖u i‖) • u i) (∑ j, (v j / ‖u j‖) • u j) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right, pearsonCorr]
      ring
    rw [key]
    exact real_inner_self_nonneg

import OMAStatements.S_mo_482122
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open OMA.S_mo_482122

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  have hzz : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := by
    intro z hz
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hzz' : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := fun z hz => by
    rw [mul_comm]; exact hzz z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    rw [Matrix.mem_unitaryGroup_iff]
    unfold ψ
    rw [star_smul, smul_mul_smul_comm, Matrix.mem_unitaryGroup_iff.mp hw.1, star_star, hzz z hz, one_smul]
  · intro w w' z z'
    unfold ψ
    rw [smul_mul_smul_comm, star_mul, mul_comm (star z')]
  · intro U hU
    have hd : star U.det * U.det = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      have h2 := congrArg Matrix.det this
      rw [Matrix.det_mul, Matrix.det_one] at h2
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h2
      exact h2
    have hdn : ‖U.det‖ = 1 := by
      have h3' : (Complex.normSq U.det : ℂ) = 1 := by
        rw [← Complex.mul_conj, mul_comm]; exact hd
      have h3 : Complex.normSq U.det = 1 := by exact_mod_cast h3'
      rw [Complex.normSq_eq_norm_sq] at h3
      have := norm_nonneg U.det
      nlinarith [sq_nonneg (‖U.det‖ - 1)]
    have hd0 : U.det ≠ 0 := by
      intro h; rw [h] at hdn; simp at hdn
    set z : ℂ := (U.det)⁻¹ ^ ((1 : ℂ) / n) with hzdef
    have hzn : z ^ n = (U.det)⁻¹ := by
      rw [hzdef, one_div]
      exact Complex.cpow_nat_inv_pow _ (by omega)
    have hz : ‖z‖ = 1 := by
      have h4 : ‖z‖ ^ n = 1 := by
        rw [← norm_pow, hzn, norm_inv, hdn, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h4
    refine ⟨z • U, z, ⟨?_, ?_⟩, hz, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at *
      rw [star_smul, smul_mul_smul_comm, hU, hzz' z hz, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hzn, inv_mul_cancel₀ hd0]
    · unfold ψ
      rw [smul_smul, hzz z hz, one_smul]
  · intro w z hw hz
    unfold ψ
    constructor
    · intro h
      have hw' : w = z • 1 := by
        rw [← h, smul_smul, hzz' z hz, one_smul]
      refine ⟨?_, hw'⟩
      have := hw.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at this
      exact this
    · rintro ⟨-, rfl⟩
      rw [smul_smul, hzz z hz, one_smul]

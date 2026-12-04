import OMAStatements.S_mo_272185

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  calc
    trace ((Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U)) =
        trace (Uᴴ * (Yᴴ * ((U * Uᴴ) * Y)) * U) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    _ = trace (Uᴴ * (Yᴴ * Y) * U) := by rw [hU, one_mul]
    _ = trace (Yᴴ * Y) := by
      rw [trace_mul_comm, ← mul_assoc, hU, one_mul]

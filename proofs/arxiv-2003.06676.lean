import OMAStatements.S_arxiv_2003_06676

namespace OMAProof2003

lemma shift_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : 0 ≤ B) :
    ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ ≤ ‖B‖ / 2 := by
  have hsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB
  have h : cfc (fun x : ℝ => x - ‖B‖ / 2) B = B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2) := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => ‖B‖ / 2) B, cfc_id' ℝ B, cfc_const (‖B‖ / 2) B]
  rw [← h]
  refine norm_cfc_le (by positivity) ?_
  intro x hx
  have h0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB hx
  have h1 : ‖x‖ ≤ ‖B‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx
  rw [Real.norm_eq_abs] at h1 ⊢
  rw [abs_of_nonneg h0] at h1
  rw [abs_le]; constructor <;> linarith

lemma comm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : H →L[ℂ] H) : ‖X * Y - Y * X‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
  calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * (‖X‖ * ‖Y‖) := by ring

lemma comm_shift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : H →L[ℂ] H) (r : ℝ) :
    X * Y - Y * X = (X - algebraMap ℝ (H →L[ℂ] H) r) * Y - Y * (X - algebraMap ℝ (H →L[ℂ] H) r) := by
  have := Algebra.commutes r Y
  rw [sub_mul, mul_sub, this]; abel

end OMAProof2003

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  set A := B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2) with hA
  have hAn : ‖A‖ ≤ ‖B‖ / 2 := OMAProof2003.shift_norm B hB
  have e1 : B * C - C * B = A * C - C * A := OMAProof2003.comm_shift B C _
  refine ⟨?_, fun hC => ?_⟩
  · rw [e1]
    calc ‖A * C - C * A‖ ≤ 2 * (‖A‖ * ‖C‖) := OMAProof2003.comm_le A C
      _ ≤ 2 * (‖B‖ / 2 * ‖C‖) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · set D := C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2) with hD
    have hDn : ‖D‖ ≤ ‖C‖ / 2 := OMAProof2003.shift_norm C hC
    have e2 : C * A - A * C = D * A - A * D := OMAProof2003.comm_shift C A _
    have e3 : A * C - C * A = A * D - D * A := by
      rw [← neg_sub (C * A), e2, neg_sub]
    rw [e1, e3]
    calc ‖A * D - D * A‖ ≤ 2 * (‖A‖ * ‖D‖) := OMAProof2003.comm_le A D
      _ ≤ 2 * (‖B‖ / 2 * (‖C‖ / 2)) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring

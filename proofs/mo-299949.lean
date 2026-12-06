import OMAStatements.S_mo_299949

open Matrix

/-- Diagonal entry of `W diag(lam) Wᴴ` as a weighted sum of squared moduli. -/
lemma OMA.mo299949_diag_entry {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ)
    (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i =
      ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def, ← Complex.mul_conj]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hd⟩
    have hBU : B * (Bᴴ * W) = W := by
      rw [← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, hW1, Matrix.mul_one]
    refine ⟨Bᴴ * W, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hBU, hW1]
    · rw [conjTranspose_mul, conjTranspose_conjTranspose]
      calc Bᴴ * W * (Wᴴ * B) = Bᴴ * (W * Wᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = (Bᴴ * B) * (Bᴴ * B) := by rw [hW2]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.one_mul]
    · intro i
      rw [hBU]
      have h := hd i
      rw [OMA.mo299949_diag_entry] at h
      exact_mod_cast h.symm
  · rintro ⟨U, hU1, hU2, hd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul]
      calc Uᴴ * Bᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one, hU1]
    · rw [conjTranspose_mul]
      calc B * U * (Uᴴ * Bᴴ) = B * (U * Uᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hU2, Matrix.mul_one]
    · intro i
      rw [OMA.mo299949_diag_entry, hd i]

import OMAStatements.S_mo_26250

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  constructor
  · rw [h, inv_inv, pow_two]
  · have himage : φ t * φ a * (φ t)⁻¹ = (φ a)⁻¹ := by
      simpa only [map_mul, map_inv] using congrArg (fun x : G => φ x) h
    have hinv : φ a = (φ a)⁻¹ := by
      calc
        φ a = φ t * φ a * (φ t)⁻¹ := by
          rw [mul_comm (φ t) (φ a), mul_assoc, mul_inv_cancel, mul_one]
        _ = (φ a)⁻¹ := himage
    calc
      φ (a ^ 2) = φ a * φ a := by rw [map_pow, pow_two]
      _ = (φ a)⁻¹ * φ a := congrArg (fun x : A => x * φ a) hinv
      _ = 1 := inv_mul_cancel _

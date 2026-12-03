import OMAStatements.S_mo_303926

open OMA.S_mo_303926

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun x : ℝ => a * Real.cos x + b * Real.sin x) (fp a b t) t
    rw [show fp a b t = a * (-Real.sin t) + b * Real.cos t by
      unfold fp
      ring]
    exact ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
  · change HasDerivAt (fun x : ℝ => -a * Real.sin x + b * Real.cos x) (-f a b t) t
    rw [show -f a b t = -a * Real.cos t + b * (-Real.sin t) by
      unfold f
      ring]
    exact ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
  · calc
      f a b t * (-f a b t) - (fp a b t)^2 =
          -(a^2 + b^2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
        unfold f fp
        ring
      _ = -(a^2 + b^2) := by rw [Real.sin_sq_add_cos_sq, mul_one]

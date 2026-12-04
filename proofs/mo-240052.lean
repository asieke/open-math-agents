import OMAStatements.S_mo_240052

open MeasureTheory Set InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  apply b.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  change b.repr f n = 0
  rw [b.repr_apply_apply, real_inner_comm (x := f) (y := b n)]
  have hpos : ∀ t ∈ Icc 0 T, 0 < psi t * Real.exp (-lam n * (T - t)) :=
    fun t ht => mul_pos (hp t ht) (Real.exp_pos _)
  have hcont : Continuous (fun t => psi t * Real.exp (-lam n * (T - t))) :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hweight : 0 < ∫ t in 0..T, psi t * Real.exp (-lam n * (T - t)) :=
    intervalIntegral.integral_pos hT hcont.continuousOn
      (fun t ht => (hpos t ⟨ht.1.le, ht.2⟩).le)
      ⟨0, ⟨le_rfl, hT.le⟩, hpos 0 ⟨le_rfl, hT.le⟩⟩
  have hn := hf n
  rw [real_inner_smul_right] at hn
  exact (mul_eq_zero.mp hn).resolve_left hweight.ne'

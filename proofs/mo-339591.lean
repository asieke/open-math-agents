import OMAStatements.S_mo_339591

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t ht0 ht1
  have hpos : 0 < a₀ - 4 * t := by linarith
  have hda : HasDerivAt (fun t : ℝ => a₀ - 4 * t) (-2 * 2) t := by
    have := ((hasDerivAt_id t).const_mul 4).const_sub a₀
    exact this.congr_deriv (by ring)
  refine ⟨hpos, hda, ?_, ?_, ?_⟩
  · have hQ : OMA.S_mo_339591.Q (2 / a₀) (2 / a₀) (2 / a₀) = 0 := by
      unfold OMA.S_mo_339591.Q; ring
    simp only [hQ, neg_zero]
    exact hasDerivAt_const t _
  · have hQ : OMA.S_mo_339591.Q (2 / (a₀ - 4 * t)) (2 / (a₀ - 4 * t))
        (2 / (a₀ - 4 * t)) = 0 := by
      unfold OMA.S_mo_339591.Q; ring
    simp only [hQ, neg_zero, zero_add]
    have := (hda.inv hpos.ne').const_mul 2
    have hf : (fun s : ℝ => 2 / (a₀ - 4 * s)) =
        fun y => 2 * (fun t => a₀ - 4 * t)⁻¹ y := by
      funext s; simp [div_eq_mul_inv]
    rw [hf]
    refine this.congr_deriv ?_
    field_simp
  · intro ht
    show 2 / a₀ < 2 / (a₀ - 4 * t)
    apply div_lt_div_of_pos_left (by norm_num) hpos (by linarith)

import OMAStatements.S_mo_287681

open Set OMA.S_mo_287681

lemma part2 : ∀ (D : Set ℂ) (F G : Set (ℂ → ℂ)) (e : ℂ ≃ₜ ℂ), F = (fun g => g ∘ e) '' G →
    convexFor D F → convexFor (e '' D) G := by
  intro D F G e hF hc K hK hKc
  have hK' : e.symm '' K ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hK hv
    simpa using hu
  have h1 := hc _ hK' (hKc.image e.symm.continuous)
  have heq : hull (e '' D) G K = e.symm ⁻¹' hull D F (e.symm '' K) := by
    ext z
    simp only [hull, mem_ofPred_eq, mem_preimage, hF, forall_mem_image, Function.comp_apply,
      Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨?_, h⟩
      obtain ⟨u, hu, rfl⟩ := hz
      simpa using hu
    · rintro ⟨hz, h⟩
      exact ⟨⟨_, hz, by simp⟩, h⟩
  rw [heq]
  exact e.symm.isCompact_preimage.mpr h1

lemma ballConvex : holDomain (Metric.ball (0:ℂ) 1) := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0:ℂ) 1).isConnected ⟨0, by simp⟩, ?_⟩
  intro K hK hKc
  obtain ⟨r, hr1, hKr⟩ : ∃ r : ℝ, r < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, by norm_num, by simp [h]⟩
    · obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖x‖, by simpa using hK hx, fun w hw => hmax hw⟩
  have hsub : hull (Metric.ball (0:ℂ) 1) {g | DifferentiableOn ℂ g (Metric.ball 0 1)} K
      ⊆ Metric.closedBall 0 r := by
    intro z hz
    have := hz.2 id (differentiableOn_id) r hKr
    simpa using this
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 r) ?_ hsub
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzr : z ∈ Metric.closedBall (0:ℂ) r := closure_minimal hsub Metric.isClosed_closedBall hz
  have hzD : z ∈ Metric.ball (0:ℂ) 1 := by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hzr ⊢; linarith
  refine ⟨hzD, fun g hg s hs => ?_⟩
  have hgc : ContinuousAt g z :=
    ((hg z hzD).differentiableAt (Metric.isOpen_ball.mem_nhds hzD)).continuousAt
  have hc : ContinuousWithinAt (fun x => ‖g x‖) (hull (Metric.ball (0:ℂ) 1)
      {g | DifferentiableOn ℂ g (Metric.ball 0 1)} K) z :=
    (continuous_norm.continuousAt.comp hgc).continuousWithinAt
  have := hc.mem_closure hz (t := Iic s) (fun x hx => hx.2 g hg s hs)
  simpa [closure_Iic] using this

theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  refine ⟨⟨Metric.ball 0 1, fun z => z ^ 2, ballConvex, by fun_prop, ?_, ?_⟩, part2⟩
  · have : (fun z : ℂ => z ^ 2) '' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext w
      simp only [mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [norm_pow]; nlinarith [norm_nonneg z]
      · intro hw
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
        refine ⟨z, ?_, hz⟩
        have : ‖z‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hz]
        nlinarith [norm_nonneg z]
    rw [this]; exact ballConvex
  · intro h
    have := @h (1/2) (by simp; norm_num) (-1/2) (by simp; norm_num) (by norm_num)
    norm_num at this

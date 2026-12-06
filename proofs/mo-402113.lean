import OMAStatements.S_mo_402113

open Set

theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c₁ c₂ N₁ N₂ G₁ G₂ a₁ a₂ hf hc₁ hc₂ hd₁ hd₂ hn₁ hn₂ hG₁ hG₂
  have hsymm : IsSymmSndFDerivAt ℝ f p :=
    hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hg : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH := hg.hasFDerivAt
  have key : ∀ (c N : ℝ → E) (G : ℝ → ℝ) (a v : E),
      c 0 = p → HasDerivWithinAt c v (Iic 0) 0 → HasDerivWithinAt N a (Iic 0) 0 →
      (∀ t ∈ Iic 0, G t = fderiv ℝ f (c t) (N t)) →
      derivWithin G (Iic 0) 0 = fderiv ℝ (fderiv ℝ f) p v (N 0) + fderiv ℝ f p a := by
    intro c N G a v h0 hc hN hG
    have h1 : HasDerivWithinAt (fun t => fderiv ℝ f (c t)) (fderiv ℝ (fderiv ℝ f) p v) (Iic 0) 0 := by
      have := (h0 ▸ hH : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (c 0))
      exact this.comp_hasDerivWithinAt 0 hc
    have h2 := h1.clm_apply hN
    have h3 : HasDerivWithinAt G (fderiv ℝ (fderiv ℝ f) p v (N 0) + (fderiv ℝ f (c 0)) a) (Iic 0) 0 := by
      refine h2.congr hG (hG 0 (by simp))
    rw [h0] at h3
    exact h3.derivWithin (uniqueDiffWithinAt_Iic 0)
  rw [key c₁ N₁ G₁ a₁ _ hc₁ hd₁ hn₁ hG₁, key c₂ N₂ G₂ a₂ _ hc₂ hd₂ hn₂ hG₂]
  rw [hsymm (N₂ 0) (N₁ 0)]
  abel

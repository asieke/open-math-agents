import OMAStatements.S_arxiv_1804_08475

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  let F (s : Γ) : Equiv.Perm Y := a s * l (c s) * μ s
  have hprod (s t : Γ) :
      F s * F t =
        a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    let g := (σ s).symm (c s)
    have hc : μ s * l g = l (c s) * μ s := by
      simpa only [g, MulEquiv.apply_symm_apply] using hcompat s g
    calc
      F s * F t = a s * (l (c s) * μ s) * a t * l (c t) * μ t := by
        simp only [F, mul_assoc]
      _ = a s * (μ s * l g) * a t * l (c t) * μ t := by rw [hc]
      _ = a s * μ s * (l g * a t) * l (c t) * μ t := by simp only [mul_assoc]
      _ = a s * μ s * (a t * l g) * l (c t) * μ t := by rw [(hcomm t g).eq]
      _ = a s * (μ s * a t * (μ s)⁻¹) * (μ s * l g) * l (c t) * μ t := by
        group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s) * (μ s * l (c t)) * μ t := by
        rw [hc]
        simp only [mul_assoc]
      _ = _ := by
        rw [hcompat s (c t), map_mul l, map_mul μ]
        simp only [mul_assoc]
  have hdefect (s t : Γ) :
      F s * F t * (F (s * t))⁻¹ =
        a s * (μ s * a t * (μ s)⁻¹) *
          l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ := by
    rw [hprod]
    simp only [F, map_mul l, map_inv l, mul_inv_rev]
    group
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    have heq (u : Γ) : μ₀ u = F u := hμ₀ u
    rw [← hdefect s t, ← heq s, ← heq t, ← heq (s * t), ← map_mul]
    exact mul_inv_cancel _
  · intro h
    have hmul (s t : Γ) : F (s * t) = F s * F t :=
      (mul_inv_eq_one.mp ((hdefect s t).trans (h s t))).symm
    have hone : F 1 = 1 := by
      apply mul_left_cancel (a := F 1)
      simpa only [one_mul, mul_one] using (hmul 1 1).symm
    exact ⟨{ toFun := F, map_one' := hone, map_mul' := hmul }, fun _ => rfl⟩

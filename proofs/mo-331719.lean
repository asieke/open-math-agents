import OMAStatements.S_mo_331719

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  dsimp only
  have hfst : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℂ × ℂ → ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := hasFDerivAt_snd
  have hsq : HasFDerivAt (𝕜 := ℂ) (fun z : ℂ × ℂ => z.1 ^ 2) 0 0 := by
    apply (hfst.pow 2).congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    simp [smul_apply]
  have hF : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    simpa [ContinuousLinearMap.fst_prod_snd] using hfst.prodMk (hsnd.add hsq)
  have hφ : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    simpa [ContinuousLinearMap.fst_prod_snd] using hfst.prodMk (hsnd.sub hsq)
  refine ⟨by fun_prop, by fun_prop, by simp, by simp, hF.fderiv, hφ.fderiv, ?_⟩
  intro z
  simp

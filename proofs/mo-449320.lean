import OMAStatements.S_mo_449320

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  refine ⟨fun n => 1, fun n => (if Even n then (1:ℝ) else 1/2) • (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ), ?_, ?_, ?_⟩
  · intro n
    refine ⟨Matrix.PosDef.one, ?_, ?_⟩
    · apply Matrix.PosDef.smul Matrix.PosDef.one
      split_ifs <;> norm_num
    · intro i j hij
      simp [Matrix.one_apply_ne hij]
  · intro n F hF
    unfold OMA.S_mo_449320.statistic
    have key : ∀ c : ℝ, c ≠ 0 → Matrix.trace ((F * (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ) * F.transpose) * (F * (c • (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ)) * F.transpose)⁻¹) = c⁻¹ * ((n:ℝ)+1) := by
      intro c hc
      have hinv : (c • (F * F.transpose))⁻¹ = c⁻¹ • (F * F.transpose)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hF, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv]
      rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul, Matrix.trace_one]
      simp
    dsimp only
    split_ifs with h
    · rw [key 1 one_ne_zero]; field_simp
    · rw [key (1/2) (by norm_num)]; field_simp
  · rintro ⟨l, hl⟩
    have h1 := hl.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (h1.sub hl)
    rw [sub_self] at h2
    have hfun : (fun n : ℕ => (if Even (n+1) then (1:ℝ) else 2) - (if Even n then (1:ℝ) else 2))
        = fun n => if Even n then 1 else -1 := by
      funext n
      rcases Nat.even_or_odd n with h | h
      · have : ¬ Even (n+1) := by rw [Nat.even_add_one]; exact not_not.mpr h
        simp [h, this]; norm_num
      · have : Even (n+1) := h.add_one
        have h' : ¬ Even n := Nat.not_even_iff_odd.mpr h
        simp [h', this]; norm_num
    have h3 : Filter.Tendsto (fun n : ℕ => (if Even (n+1) then (1:ℝ) else 2) - (if Even n then (1:ℝ) else 2)) Filter.atTop (nhds 0) := h2
    rw [hfun] at h3
    have h4 := h3.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : (0:ℕ) < 2))
    have h5 : ((fun n : ℕ => if Even n then (1:ℝ) else -1) ∘ fun n => 2 * id n) = fun _ => 1 := by
      funext n; simp
    rw [h5] at h4
    have := tendsto_nhds_unique tendsto_const_nhds h4
    norm_num at this

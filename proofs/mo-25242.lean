import OMAStatements.S_mo_25242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, hM⟩
  let c : ℝ := r / ((M + 1 : ℕ) + 1)
  have hc : 0 < c := by positivity
  let f : Fin (M+1) → ℂ := fun i => ((i : ℕ) * c : ℝ)
  have finj : Function.Injective f := by
    intro i j h
    have h1 : ((i : ℕ) * c : ℝ) = ((j : ℕ) * c : ℝ) := by simp only [f] at h; exact_mod_cast h
    have h2 : (i : ℕ) = (j : ℕ) := by
      have := mul_right_cancel₀ hc.ne' h1
      exact_mod_cast this
    exact Fin.ext h2
  have hnorm : ∀ i, ‖f i‖ < r := by
    intro i
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    have : (i : ℕ) * c < r := by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
      have : (i : ℕ) * c < ((M + 1 : ℕ) + 1 : ℝ) * c := by nlinarith
      have e : ((M + 1 : ℕ) + 1 : ℝ) * c = r := by
        simp only [c]; field_simp
      linarith
    rw [abs_of_nonneg (by positivity)]
    exact this
  have key := hM (fun p => (∏ i, (p.1 - f i) - p.1, 0)) (by
    intro p
    refine AnalyticAt.prod ?_ analyticAt_const
    refine AnalyticAt.sub ?_ ?_
    · refine Finset.analyticAt_fun_prod (𝕜 := ℂ) Finset.univ (fun i _ => ?_)
      exact (analyticAt_fst (𝕜 := ℂ)).sub analyticAt_const
    · exact analyticAt_fst (𝕜 := ℂ)) (M+1) ⟨f, finj⟩ hnorm (by
    ext ⟨z, w⟩
    simp only [OMA.S_mo_25242.zeros, OMA.S_mo_25242.slice, Set.mem_ofPred_eq, Set.mem_iUnion,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : ∏ i, (z - f i) = 0 := by
        have := congrArg Prod.fst h3
        simpa using this
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h4
      exact ⟨i, (sub_eq_zero.mp hi), h2⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨?_, h2, ?_⟩
      · rw [h1]; exact hnorm i
      · have : ∏ j, (z - f j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; simp)
        ext <;> simp [this])
  omega
